# Collision parity separates modular witness circuits in characteristic two and odd characteristic

**Karan Javaji · 7 December 2026 · Research preprint, v1.0.0.** [Read the paper (PDF)](paper.pdf) · [LaTeX source](main.tex) · [Cite the archived version](https://doi.org/10.5281/zenodo.24918115) · [ORCID](https://orcid.org/0009-0007-0694-5602)

Given a list of binary words, count the unordered pairs of positions holding equal words. The predicate accepts exactly when the count is even. For instance, `[a,a,b,b]` has two such pairs and is accepted. The same input fails the usual distinctness test.

| How the Boolean verifier counts its accepting witnesses | Circuit size on the same inputs |
| --- | --- |
| Modulo two | At most $40N$, including witness bits. |
| Over any fixed finite field of odd characteristic | Greater than $cN$ for every constant $c$, for all sufficiently large list widths. This holds for exact zero/one output and for acceptance on any nonzero residue. |

Here the input is a list of $2^k$ words, each $2k$ bits long, and $N=2k\,2^k$. The verifier has arbitrary fan-in-two Boolean gates, and each gate may feed multiple consumers. Size counts gates plus hidden witness bits. Collision parity has a deterministic polynomial-time algorithm. P versus NP remains open.

## Where the lower bound comes from

Take one copy of a collision-parity verifier and append a guessed sorted list of candidate words. A selector chooses which candidates to include and fills the other slots with distinct dummies. Summing the answers with alternating signs cancels every candidate except the sorted copy of a distinct input. The surviving weight is a power of two, which has an inverse in odd characteristic. A distinctness network results, and its size includes every gate and hidden bit of the verifier. The companion result describes the single field element that all proper marginals of a shared Boolean boundary can miss. A linear-size verifier and a linear-size downstream test exhibit the discrepancy.

The proof imports the formal many-list theorem from the OpenAI preprint. Daniel Weis supplied the circuit model and observed the linear same-modulus construction. The signed transfer to odd fields is the focus of this note. Its priority is open. The companion marginal calculation is related to the classical binary marginal kernel in Thomas Kahle's *On Boundaries of Statistical Models*, Example 2.5.1. An AI-assisted workflow contributed to the reduction, formalization and exposition. [OpenAI formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) · [Weis's manuscript](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/main.tex) · [Kahle's example](https://ul.qucosa.de/api/qucosa%3A11003/attachment/ATT-0/#page=59)

For a small worked check, run `python3 example.py`. It exhausts 641 short inputs. The lists `[0,1,2,3]` and `[0,0,1,1]` both have even collision counts, while their signed sums are 8 and 0 respectively.

## Read the formal statements

| File | Main declaration |
| --- | --- |
| [ParitySeparation.lean](ParitySeparation.lean) | `collision_parity_separation` states both asymptotic bounds for the same predicate. |
| [ParityLower.lean](ParityLower.lean) | `realizes_of_parity` bounds the distinctness realization by $300N_w+6S+30$ for a verifier of charged size $S$ on the widened input. |
| [FieldTransfer.lean](FieldTransfer.lean) | `physical_field_sum` and `transfer_size` account for the contracted wires and the normalization. |
| [ParityUpper.lean](ParityUpper.lean) and [ParityWitnessCount.lean](ParityWitnessCount.lean) | `parity_upper` builds the address verifier. Exactly one default witness and one witness per equal pair accept. |
| [FieldSupport.lean](FieldSupport.lean) | `parity_nonzero_superlinear` handles arbitrary nonzero accepting residues. |
| [MarginalKernel.lean](MarginalKernel.lean), [SharedContinuation.lean](SharedContinuation.lean) and [Shadow.lean](Shadow.lean) | Recover the missing joint value, compute its effect on a downstream test, and realize the ambiguity with one hidden bit. |

## Rebuild and check both kernels

On a 64-bit Linux machine with Bash, Git, curl, Python 3, a C/C++ build toolchain and [elan](https://github.com/leanprover/elan), run the following from the release directory. Allow disk space for two Lean toolchains, the upstream Lake dependencies, Mathlib's cache and a roughly 450 MiB uncompressed proof export.

```sh
bash verify-lean.sh
```

The verifier retrieves public, pinned dependencies, checks the SHA-256 of the Weis module, builds the original sources in dependency order, audits the axioms and runs `leanchecker --fresh`. It then exports the named proofs, checks that each has a body, and runs the independent `con-ron --verified` checker. The last line prints the export's path. Set `VERIFY_WORK` to a dedicated scratch directory to reuse the dependency checkouts on a subsequent run. If elan is installed outside PATH, add its bin directory first.

For a previously generated export and an installed independent toolchain, run `bash verify-lean.sh --certificate /path/to/proof.ndjson`. Gzip-compressed exports also work. Set `CON_RON` to an absolute path to the official 4.35.0 checker if using a standalone installation. The standalone certificate includes upstream dependency proofs and is regenerated locally. For a lightweight file-integrity check, use `bash verify-lean.sh --check-files`.

| Component | Pinned version |
| --- | --- |
| Native Lean kernel / independent con-ron | Lean [4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) / [4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) |
| OpenAI formalization | [3344da59991ed94f9ba711217b29c1d760badfa6](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean) |
| Weis circuit translation | [eea4c995b8693f510be51cb685765864863046fb](https://github.com/danielweis/list-distinctness-circuits/tree/eea4c995b8693f510be51cb685765864863046fb) |
| Lean proof exporter | [076e8e57707e813375e8f9da8bf989799ace9680](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) |

The verification record covers 21 original modules and Weis's fetched module. Native Lean accepted the final module in a fresh environment. Con-ron accepted the export containing 44,243 declarations, including all 31 named theorem bodies. The axiom report also covers the imported many-list theorem. [Verification record](verification.txt) · [Theorem list](targets.txt) · [Axiom report](axioms.txt)

## Citation and reuse

Javaji, K. (2026). *Collision parity separates modular witness circuits in characteristic two and odd characteristic* (v1.0.0). Zenodo. [DOI 10.5281/zenodo.24918115](https://doi.org/10.5281/zenodo.24918115)

The note and research documentation use CC BY 4.0. The original code uses MIT. Upstream terms remain with their respective projects. [License scope](LICENSE-NOTE.md) · [Software license](LICENSE) · [Machine-readable citation](CITATION.cff)
