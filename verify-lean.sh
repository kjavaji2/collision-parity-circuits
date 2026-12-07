#!/usr/bin/env bash
# Verify this release from public sources, or independently check a locally generated export.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
native=leanprover/lean4:v4.34.1
independent=leanprover/lean4:v4.35.0
upstream_rev=3344da59991ed94f9ba711217b29c1d760badfa6
exporter_rev=076e8e57707e813375e8f9da8bf989799ace9680
weis_rev=eea4c995b8693f510be51cb685765864863046fb
weis_sha=8e33c378d6225b76a414e06cd55e385f00b6b820f3d274f025557ff4403a427b

check_inputs() {
  python3 - "$root" <<'PY'
from pathlib import Path
import hashlib, sys
root = Path(sys.argv[1])
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Release checksum mismatch: " + name)
print("Release files match SHA256SUMS")
PY
}

check_certificate() {
  local file=$1
  local targets=()
  while IFS= read -r name; do targets+=("$name"); done < "$root/targets.txt"
  python3 "$root/check_export_targets.py" "$file" "${targets[@]}"
  if [[ -n "${CON_RON:-}" ]]; then
    "$CON_RON" --verified --jobs="${JOBS:-4}" "$file"
  else
    elan run "$independent" con-ron --verified --jobs="${JOBS:-4}" "$file"
  fi
}

if [[ ${1:-} == --help ]]; then
  echo "bash verify-lean.sh [--check-files | --certificate FILE.ndjson[.gz]]"
  exit 0
fi
check_inputs
if [[ $# == 1 && $1 == --check-files ]]; then exit 0; fi
if [[ $# == 2 && $1 == --certificate ]]; then
  if [[ $2 == *.gz ]]; then
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    gzip -dc "$2" >"$scratch/proof.ndjson"
    check_certificate "$scratch/proof.ndjson"
  else
    check_certificate "$2"
  fi
  exit 0
fi
if [[ $# != 0 ]]; then echo 'Use --help for the supported options.' >&2; exit 2; fi

for tool in git curl elan python3; do command -v "$tool" >/dev/null || { echo "Missing $tool; see README.md" >&2; exit 1; }; done
export ELAN_TOOLCHAIN="$native"
elan toolchain install "$native"
if [[ -z "${CON_RON:-}" ]]; then elan toolchain install "$independent"; fi
# A separate build directory avoids touching the release and preserves the export.
work=${VERIFY_WORK:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
echo "Build directory: $work"
pinned_checkout() {
  local url=$1 rev=$2 path=$3
  if [[ ! -e $path ]]; then
    git init -q "$path"
    git -C "$path" remote add origin "$url"
  fi
  [[ $(git -C "$path" remote get-url origin) == "$url" ]] || { echo "Unexpected origin at $path" >&2; exit 1; }
  if ! git -C "$path" cat-file -e "$rev^{commit}" 2>/dev/null; then
    git -C "$path" fetch --depth=1 --filter=blob:none origin "$rev"
  fi
  if [[ $url == https://github.com/openai/math.git ]]; then git -C "$path" sparse-checkout set lean; fi
  git -C "$path" checkout --detach --quiet "$rev"
  [[ $(git -C "$path" rev-parse HEAD) == "$rev" ]]
  git -C "$path" diff --exit-code HEAD -- >/dev/null || { echo "Modified upstream source in $path" >&2; exit 1; }
}
pinned_checkout https://github.com/openai/math.git "$upstream_rev" "$work/upstream"
pinned_checkout https://github.com/leanprover/lean4export.git "$exporter_rev" "$work/exporter"
modules=$(mktemp -d "$work/proof.XXXXXXXX")
curl -fsSL --retry 2 "https://raw.githubusercontent.com/danielweis/list-distinctness-circuits/$weis_rev/CircuitLowerBound.lean" -o "$modules/CircuitLowerBound.lean"
python3 - "$modules/CircuitLowerBound.lean" "$weis_sha" <<'PY'
import hashlib, pathlib, sys
if hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != sys.argv[2]:
    sys.exit("Unexpected source hash for CircuitLowerBound.lean")
PY
while read -r digest name; do
  case "$name" in *.lean) cp "$root/$name" "$modules/$name" ;; esac
done < "$root/SHA256SUMS"
(cd "$work/exporter" && elan run "$native" lake build lean4export)
cd "$work/upstream/lean"
elan run "$native" lake exe cache get
elan run "$native" lake build \
  OAI.LinearAlgebra.MatrixExponent.Distinctness OAI.LinearAlgebra.MatrixExponent.Diagram.Permute \
  OAI.LinearAlgebra.MatrixExponent.CompareExchange OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard \
  OAI.LinearAlgebra.MatrixExponent.AdjacentDuplicates OAI.LinearAlgebra.MatrixExponent.Network.Dense \
  Cslib.Computability.Circuit.Complexity Cslib.Computability.Circuit.Full \
  Cslib.Computability.Circuit.Boolean.Complexity Complexity.Computability.Circuit.Boolean.ElementDistinctness \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Field.ZMod Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  Mathlib.Data.ZMod.Basic Mathlib.FieldTheory.Finite.Basic
elan run "$native" lake env bash -s -- "$modules" "$root" "$work/exporter/.lake/build/bin/lean4export" <<'BUILD'
set -euo pipefail
paths=$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
export LEAN_PATH="$1:$paths"
cd "$1"
for m in CircuitLowerBound Accounting CollisionSum CollisionWiring CollisionNetwork QueryCompletion SelectedWords Candidates GroupedQuery FlatQuery CircuitSlots FieldTransfer PairLookup ParityWitnessCount ParityUpper ParityLower FieldSupport ParitySeparation SharedBoundary Shadow MarginalKernel SharedContinuation; do
  lean -o "$m.olean" "$m.lean"
done
targets=()
while IFS= read -r name; do targets+=("$name"); done <"$2/targets.txt"
{
  echo 'import SharedContinuation'
  for name in "${targets[@]}" OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList; do echo "#print axioms $name"; done
} >ReleaseAxioms.lean
lean ReleaseAxioms.lean >release-axioms.txt
python3 "$2/check_axioms.py" release-axioms.txt "$2/targets.txt"
leanchecker --fresh -v SharedContinuation
"$3" SharedContinuation -- "${targets[@]}" >proof.ndjson
BUILD
check_certificate "$modules/proof.ndjson"
echo "Checked export: $modules/proof.ndjson"
