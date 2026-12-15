import OMAStatements.S_mo_255650
import Mathlib

/-!
Induction counts the interior degrees and bounds the boundary length.
Combine these counts with the two incidence equations and scale the inequalities.
-/

open OMA.S_mo_255650 in
theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  have interior (l : List ℕ) (h : ∀ d ∈ l, 4 ≤ d) :
      listSum l = 4 * l.length + negCurvExcess l ∧
      countGe5 l ≤ negCurvExcess l ∧ countGe5 l + countEq4 l = l.length := by
    unfold negCurvExcess
    induction l with
    | nil => simp [listSum, countGe5, countEq4]
    | cons x l ih =>
      simp only [List.forall_mem_cons] at h
      specialize ih h.2
      simp only [List.length_cons, List.map_cons, listSum, countGe5, countEq4]
      split_ifs <;> omega
  have lower (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ d) : l.length ≤ listSum l := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      simp only [List.forall_mem_cons] at h
      specialize ih h.2
      rw [List.length_cons, listSum]
      omega
  have emptyBlock (l : List ℕ) (h : listSum l < l.length) : ∃ b ∈ l, b = 0 := by
    by_contra hn
    push Not at hn
    exact h.not_ge (lower l fun d hd => Nat.pos_of_ne_zero (hn d hd))
  refine ⟨?_, ?_, ⟨emptyBlock, ?_⟩, ?_⟩
  · intro l b A e h₁ h₂ h₃ h
    have := interior l h
    omega
  · intro l b A e h₁ h₂ h₃ h hb
    have := interior l h
    have lb := lower b hb
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p q hp hq
    have h₄ : 4 * A + 20 ≤ 4 * countEq4 l + 6 * b.length := by omega
    nlinarith only [Nat.mul_le_mul_right b.length hp, hq, Nat.mul_le_mul_left q h₄,
      Nat.zero_le q]
  · intro l b z A e h₁ h₂ h₃ h hb hz hk
    have := interior l h
    have lb := lower b hb
    exact emptyBlock z (by omega)
  · intro l A n p q k s r hl h ha hr hp hq
    refine ⟨emptyBlock l (by omega), ?_⟩
    nlinarith only [hp, hq, Nat.mul_le_mul_left q ha, Nat.mul_le_mul_left q hr]
