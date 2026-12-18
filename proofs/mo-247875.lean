import OMAStatements.S_mo_247875
import Mathlib

/-!
Check the product rule by parity. Positive differential coefficients
are nonzero, and factoring off degree two kills all higher derivations.
-/

open OMA.S_mo_247875 in
theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  have hs (n : ℕ) (hn : n ≠ 0) : s n ≠ 0 := by
    unfold s
    split
    · exact_mod_cast (show n / 2 ≠ 0 by omega)
    · exact one_ne_zero
  have he : ((0,1) : A) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.snd h : (1 : ℚ) = 0)
  refine ⟨⟨⟨_, he, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ⟨_, he, by simp [times, ha, Prod.ext_iff]⟩
  · intro i j
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
      simp only [structureCoeff, s] <;> split_ifs <;> try omega
    all_goals
      norm_num
    all_goals
      have e : (i + 1 + (j + 1)) / 2 = (i + 1) / 2 + (j + 1) / 2 := by omega
      rw [e, Nat.cast_add]
  · intro n a b
    simp [diff, times, mul_left_comm]
  · intro n a
    simp [diff, Prod.ext_iff]
  · intro n a
    have eq : (if n = 0 then a.1 = 0 else diff n a = 0) ↔ a.1 = 0 := by
      split
      · rfl
      · next h => simp [diff, Prod.ext_iff, hs n h]
    rw [eq]
    constructor
    · intro h
      exact ⟨(a.2 / s (n+1), 0), by simp [diff, Prod.ext_iff, h]; field_simp [hs _ (Nat.succ_ne_zero n)]⟩
    · rintro ⟨b, rfl⟩
      rfl
  · intro p t
    constructor
    · intro h
      by_cases hp : p = 0
      · subst p
        have e := h 0 0
        norm_num [structureCoeff] at e
        exact Or.inr (Or.inr (by linarith))
      by_cases h3 : 3 ≤ p
      · have e := h 2 (p-2)
        have hne : p - 2 ≠ 0 := by omega
        have heq : 2 + (p-2) = p := by omega
        norm_num [structureCoeff, hne, heq] at e
        exact Or.inr (Or.inr e)
      omega
    · rintro (rfl | rfl | rfl) <;> intro i j
      · unfold structureCoeff
        split_ifs <;> (try omega) <;> ring
      · unfold structureCoeff
        split_ifs <;> (try omega) <;> ring
      · simp
  · simp [evalAt, diff]
