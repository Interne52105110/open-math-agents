import OMAStatements.S_mo_75127
import Mathlib

/-!
The statement is false. Every listed generator is, modulo 5, upper triangular with top-left entry `±1`,
and this property is stable under products, so it holds on the whole generated submonoid. But
`P = !![2, -1; 5, -2]` and `Q = !![-2, 5; -1, 2]` are unimodular with `P * diag(1,5) * Q = diag(1,5)`, and
the top-left entry `2` of `P` is not `±1` modulo 5.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have inv : ∀ M ∈ Submonoid.closure OMA.S_mo_75127.elementary,
      (5 : ℤ) ∣ M 1 0 ∧ ((5 : ℤ) ∣ M 0 0 - 1 ∨ (5 : ℤ) ∣ M 0 0 + 1) := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      simp only [OMA.S_mo_75127.elementary, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    | one => decide
    | mul x y _ _ ihx ihy =>
      obtain ⟨⟨c, hc⟩, hx0⟩ := ihx
      obtain ⟨⟨c', hc'⟩, hy0⟩ := ihy
      have e10 : (x * y) 1 0 = x 1 0 * y 0 0 + x 1 1 * y 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have e00 : (x * y) 0 0 = x 0 0 * y 0 0 + x 0 1 * y 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e10, e00]
      refine ⟨⟨c * y 0 0 + x 1 1 * c', by rw [hc, hc']; ring⟩, ?_⟩
      rcases hx0 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hy0 with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨a * y 0 0 + b + x 0 1 * c',
          by linear_combination y 0 0 * ha + hb + x 0 1 * hc'⟩
      · exact Or.inr ⟨a * y 0 0 + b + x 0 1 * c',
          by linear_combination y 0 0 * ha + hb + x 0 1 * hc'⟩
      · exact Or.inr ⟨a * y 0 0 - b + x 0 1 * c',
          by linear_combination y 0 0 * ha - hb + x 0 1 * hc'⟩
      · exact Or.inl ⟨a * y 0 0 - b + x 0 1 * c',
          by linear_combination y 0 0 * ha - hb + x 0 1 * hc'⟩
  have hP := h !![2, -1; 5, -2] !![-2, 5; -1, 2] (by norm_num [Matrix.det_fin_two_of])
    (by norm_num [Matrix.det_fin_two_of]) (by decide)
  exact absurd (inv _ hP).2 (by decide)
