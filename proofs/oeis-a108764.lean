import OMAStatements.S_oeis_a108764

/-!
The statement is false: the count is 16, not 13.

The first five Calkin–Wilf levels contain 16 pairs `(a, b)` with `b ≤ a`. For each of them the
least prime `p` with `(p + 1) b = (q + 1) a`, `q` prime, and the partner `q` are

`(1,1): 2, 2`, `(2,1): 5, 2`, `(3,2): 5, 3`, `(3,1): 11, 3`, `(4,3): 3, 2`, `(5,2): 19, 7`,
`(5,3): 19, 11`, `(4,1): 11, 2`, `(5,4): 29, 23`, `(7,3): 13, 5`, `(8,5): 31, 19`, `(7,2): 13, 3`,
`(7,5): 41, 29`, `(8,3): 7, 2`, `(7,4): 13, 7`, `(5,1): 19, 3`.

In every case both primes are supersingular, so all 16 encodings are in `semiprimes`.
-/

open OMA.S_oeis_a108764

namespace A108764

theorem encode_eq (r : ℕ × ℕ) (p : ℕ) (hp : p ≠ 0) (hv : validNumerator r p)
    (hmin : ∀ q < p, ¬ validNumerator r q) : encode r = p * partner r p := by
  have hs : sInf {p : ℕ | validNumerator r p} = p :=
    IsLeast.csInf_eq ⟨hv, fun q hq => not_lt.mp fun hlt => hmin q hlt hq⟩
  show (if sInf {p : ℕ | validNumerator r p} = 0 then 1
    else sInf {p : ℕ | validNumerator r p} * partner r (sInf {p : ℕ | validNumerator r p})) = _
  rw [hs, if_neg hp]

theorem mem (r : ℕ × ℕ) (p : ℕ) (hp : p ≠ 0) (hv : validNumerator r p)
    (hmin : ∀ q < p, ¬ validNumerator r q) (hmem : p * partner r p ∈ semiprimes) :
    encode r ∈ semiprimes := by
  rw [encode_eq r p hp hv hmin]
  exact hmem

theorem pairs_eq : positivePairs
    = [(1, 1), (2, 1), (3, 2), (3, 1), (4, 3), (5, 2), (5, 3), (4, 1), (5, 4), (7, 3), (8, 5), (7, 2), (7, 5), (8, 3), (7, 4), (5, 1)] := by
  decide +kernel

theorem all_mem : ∀ r ∈ positivePairs, encode r ∈ semiprimes := by
  rw [pairs_eq]
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem (1, 1) 2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (2, 1) 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (3, 2) 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (3, 1) 11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (4, 3) 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (5, 2) 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (5, 3) 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (4, 1) 11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (5, 4) 29 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (7, 3) 13 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (8, 5) 31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (7, 2) 13 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (7, 5) 41 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (8, 3) 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (7, 4) 13 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact mem (5, 1) 19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem filter_length (f : ℕ × ℕ → Bool) (hf : ∀ r ∈ positivePairs, f r = true) :
    (positivePairs.filter f).length = 16 := by
  rw [List.filter_eq_self.mpr hf, pairs_eq]
  rfl

end A108764

open A108764 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro h
  have key : (16 : ℕ) = 13 :=
    (filter_length _ fun r hr => decide_eq_true (all_mem r hr)).symm.trans h
  exact absurd key (by decide)
