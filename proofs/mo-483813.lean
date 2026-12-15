import OMAStatements.S_mo_483813
import Mathlib

/-!
The last row condition is preserved by products. For an inverse, the last
diagonal entries multiply to one modulo p, so we can cancel the diagonal factor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_483813.main := by
  intro p
  let G := Matrix.GeneralLinearGroup (Fin 3) ℤ
  have row (g h : G) (hg : p ∣ g.val 2 0 ∧ p ∣ g.val 2 1) (j : Fin 3) :
      p ∣ (g * h).val 2 j - g.val 2 2 * h.val 2 j := by
    change p ∣ (g.val * h.val) 2 j - _
    rw [Matrix.mul_apply, Fin.sum_univ_three, add_sub_cancel_right]
    exact dvd_add (dvd_mul_of_dvd_left hg.1 _) (dvd_mul_of_dvd_left hg.2 _)
  have invrow (g : G) (hg : p ∣ g.val 2 0 ∧ p ∣ g.val 2 1)
      (j : Fin 3) (hj : (2 : Fin 3) ≠ j) : p ∣ (g⁻¹).val 2 j := by
    have a := row g g⁻¹ hg 2
    have b := row g g⁻¹ hg j
    rw [mul_inv_cancel] at a b
    change p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 2 - _ at a
    change p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 j - _ at b
    rw [Matrix.one_apply_eq] at a
    rw [Matrix.one_apply_ne hj] at b
    have e : (g⁻¹).val 2 j =
        (g⁻¹).val 2 j * (1 - g.val 2 2 * (g⁻¹).val 2 2) -
        (g⁻¹).val 2 2 * (0 - g.val 2 2 * (g⁻¹).val 2 j) := by ring
    exact (congrArg (fun z : ℤ => p ∣ z) e).mpr (show p ∣ (g⁻¹).val 2 j * (1 - g.val 2 2 * (g⁻¹).val 2 2) -
        (g⁻¹).val 2 2 * (0 - g.val 2 2 * (g⁻¹).val 2 j) from
      dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _))
  refine ⟨{ carrier := {g : G | p ∣ g.val 2 0 ∧ p ∣ g.val 2 1}
            one_mem' := ?_
            mul_mem' := ?_
            inv_mem' := fun {g} hg => ⟨invrow g hg 0 (by decide), invrow g hg 1 (by decide)⟩ },
          fun _ => Iff.rfl⟩
  · intro g h hg hh
    change p ∣ h.val 2 0 ∧ p ∣ h.val 2 1 at hh
    have entry (j : Fin 3) (hj : p ∣ h.val 2 j) : p ∣ (g * h).val 2 j := by
      have d := dvd_add (row g h hg j) (dvd_mul_of_dvd_right hj (g.val 2 2))
      rwa [sub_add_cancel] at d
    exact ⟨entry 0 hh.1, entry 1 hh.2⟩
  · change p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ∧ p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 1
    rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
        Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
    exact ⟨dvd_zero p, dvd_zero p⟩
