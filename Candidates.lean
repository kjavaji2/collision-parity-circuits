import CircuitLowerBound
import CollisionSum

open OAI.LinearAlgebra.MatrixExponent

namespace CollisionCandidate

/-- Words on the actual network are products with their least significant bit first. -/
def readWord : (d : Nat) → Val (word d) → Nat
  | 0, _ => 0
  | d+1, x => x.1.toNat + 2 * readWord d x.2

def writeWord : (d : Nat) → Nat → Val (word d)
  | 0, _ => ()
  | d+1, n => (n.testBit 0, writeWord d (n/2))

theorem read_lt : ∀ d (x : Val (word d)), readWord d x < 2^d
  | 0, _ => by simp [readWord]
  | d+1, x => by
    have := read_lt d x.2
    simp only [readWord, Nat.pow_succ]
    cases x.1 <;> simp <;> omega

theorem read_write : ∀ d n, n < 2^d → readWord d (writeWord d n) = n
  | 0, n, h => by simp [readWord]; omega
  | d+1, n, h => by
    rw [Nat.pow_succ] at h
    have bound : n / 2 < 2^d := by omega
    simp only [writeWord, readWord, read_write d _ bound, Nat.testBit_zero]
    by_cases odd : n%2=1 <;> simp [odd] <;> omega

theorem write_read : ∀ d (x : Val (word d)), writeWord d (readWord d x) = x
  | 0, _ => rfl
  | d+1, (b,t) => by
    cases b <;> simp [writeWord, readWord, Nat.testBit_zero, write_read d t]
    rw [show (1 + 2 * readWord d t) / 2 = readWord d t by omega, write_read]

def decode (w d : Nat) (x : Val (tree w (word d))) : List Nat :=
  (flatten w x).map (readWord d)

theorem decode_length : ∀ w d (x : Val (tree w (word d))), (decode w d x).length = 2^w
  | 0, _, _ => rfl
  | w+1, d, x => by
    change ((flatten w x.1 ++ flatten w x.2).map _).length = _
    rw [List.map_append, List.length_append]
    change (decode w d x.1).length + (decode w d x.2).length = _
    rw [decode_length w, decode_length w, Nat.pow_succ]; omega

theorem decode_bound (w d : Nat) (x : Val (tree w (word d))) :
    ∀ n ∈ decode w d x, n < 2^d := by
  intro n hn
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hn
  exact read_lt _ _

/-- On well-formed lists the length and range hypotheses below make this a two-sided inverse. -/
def encode : (w d : Nat) → List Nat → Val (tree w (word d))
  | 0, d, xs => writeWord d (xs.headD 0)
  | w+1, d, xs => (encode w d (xs.take (2^w)), encode w d (xs.drop (2^w)))

theorem decode_encode : ∀ w d (xs : List Nat), xs.length = 2^w →
    (∀ n ∈ xs, n < 2^d) → decode w d (encode w d xs) = xs
  | 0, d, xs, h, hb => by
    rcases xs with _ | ⟨a,l⟩
    · simp at h
    have e : l = [] := by simpa using h
    subst l
    simp [decode, flatten, encode, read_write d a (hb a (by simp))]
  | w+1, d, xs, h, hb => by
    rw [Nat.pow_succ] at h
    have hl : (xs.take (2^w)).length = 2^w := by simp; omega
    have hr : (xs.drop (2^w)).length = 2^w := by simp; omega
    simp only [decode, encode, flatten, List.map_append]
    change decode w d (encode w d _) ++ decode w d (encode w d _) = xs
    rw [decode_encode w d _ hl (fun n hn => hb n (List.mem_of_mem_take hn)),
        decode_encode w d _ hr (fun n hn => hb n (List.mem_of_mem_drop hn)),
        List.take_append_drop]

theorem encode_decode : ∀ w d (x : Val (tree w (word d))), encode w d (decode w d x) = x
  | 0, d, x => write_read d x
  | w+1, d, (l,r) => by
    have h : decode (w+1) d (l,r) = decode w d l ++ decode w d r := by
      simp [decode, flatten]
    rw [h]
    simp only [encode, ← decode_length w d l, List.take_left, List.drop_left,
      encode_decode w d l, encode_decode w d r]

/-- Takes the enumeration in any order. This includes the native finite-type sum. -/
theorem decoded_enumeration (w d : Nat) (ls : List (Val (tree w (word d))))
    (unique : ls.Nodup) (complete : ∀ x, x ∈ ls) :
    (ls.map (decode w d)).Perm (CollisionSum.tuples (2^d) (2^w)) := by
  apply (List.perm_ext_iff_of_nodup ?_ (CollisionSum.tuple_nodup ..)).mpr
  · intro ys
    rw [List.mem_map, CollisionSum.tuple_mem]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨decode_length _ _ _, decode_bound _ _ _⟩
    · rintro ⟨hl,hb⟩
      exact ⟨_,complete (encode w d ys),decode_encode w d ys hl hb⟩
  · apply List.pairwise_map.mpr
    exact unique.imp (fun {x y} h e => h (by
      simpa only [encode_decode] using congrArg (encode w d) e))

/-- Apply the previous exact integer contraction to a sum over native candidate wire values. -/
theorem grouped_contraction (w d : Nat) (x : Val (tree w (word d)))
    (ls : List (Val (tree w (word d)))) (unique : ls.Nodup) (complete : ∀ y, y ∈ ls) :
    (ls.map (fun y => CollisionSum.coefficient (decode w d x) (decode w d y))).sum =
      if (decode w d x).Nodup then (2:Int)^(2^w-1) else 0 := by
  have p := (decoded_enumeration w d ls unique complete).map
    (CollisionSum.coefficient (decode w d x))
  have preservation {a b : List Int} (e : a.Perm b) : a.sum = b.sum := by
    induction e with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have s := preservation p
  have h := CollisionSum.distinctness_contraction (2^d) (decode w d x)
    (by rw [decode_length]; exact Nat.two_pow_pos _) (decode_bound w d x)
  rw [decode_length] at h
  simpa [List.map_map, Function.comp_def] using s.trans h

end CollisionCandidate
