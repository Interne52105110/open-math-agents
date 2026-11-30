import OMAStatements.S_mo_223156

/-!
* Every integer is `x² - y² + z²`: `2m + 1 = (m + 1)² - m² + 0²` and `2m = m² - (m - 1)² + 1²`.
* For each pair `(k, M)` below, the `k`-th powers modulo `M` and their opposites lie in a short
  list `R` (for instance `0, ±1` for cubes modulo `9`, and `0, ±1, ±18, ±19` for seventh powers
  modulo `49`), and no sum of three elements of `R` is one of the forbidden residues. Both
  facts are finite checks in `ZMod M`.
-/

open OMA.S_mo_223156

namespace MO223156

theorem S_two : S 2 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  show ∃ x y z a b c : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧
    n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · exact ⟨m, m - 1, 1, 1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by rw [hm]; ring⟩
  · exact ⟨m + 1, m, 0, 1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by rw [hm]; ring⟩

theorem term_mem (k M : ℕ) (R : List (ZMod M))
    (h1 : ∀ X : ZMod M, X ^ k ∈ R ∧ -X ^ k ∈ R) (a x : ℤ) (ha : a = 1 ∨ a = -1) :
    ((a * x ^ k : ℤ) : ZMod M) ∈ R := by
  rcases ha with rfl | rfl
  · rw [one_mul, Int.cast_pow]
    exact (h1 _).1
  · rw [neg_one_mul, Int.cast_neg, Int.cast_pow]
    exact (h1 _).2

theorem avoids_of (k M : ℕ) (R : List (ZMod M)) (bad : List ℤ)
    (h1 : ∀ X : ZMod M, X ^ k ∈ R ∧ -X ^ k ∈ R)
    (h2 : ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, ∀ r ∈ bad, u + v + w ≠ ((r : ℤ) : ZMod M)) :
    Avoids k M bad := by
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩ hmem
  refine h2 _ (term_mem k M R h1 a x ha) _ (term_mem k M R h1 b y hb) _
    (term_mem k M R h1 c z hc) _ hmem ?_
  rw [ZMod.intCast_mod, Int.cast_add, Int.cast_add]

end MO223156

open MO223156 in
theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  refine ⟨S_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoids_of 3 9 [0, 1, 8] _ (by decide) (by decide)
  · exact avoids_of 4 8 [0, 1, 7] _ (by decide) (by decide)
  · exact avoids_of 5 11 [0, 1, 10] _ (by decide) (by decide)
  · exact avoids_of 6 9 [0, 1, 8] _ (by decide) (by decide)
  · exact avoids_of 6 13 [0, 1, 12] _ (by decide) (by decide)
  · exact avoids_of 7 29 [0, 1, 12, 17, 28] _ (by decide) (by decide)
  · exact avoids_of 7 43 [0, 1, 6, 7, 36, 37, 42] _ (by decide) (by decide +kernel)
  · exact avoids_of 7 49 [0, 1, 18, 19, 30, 31, 48] _ (by decide) (by decide +kernel)
