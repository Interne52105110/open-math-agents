import OMAStatements.S_mo_393712
import Mathlib

/-!
Cancel the unit phase against its conjugate and reindex by left translation.
-/

open OMA.S_mo_393712 in
theorem OMA.solution : type_of% @OMA.S_mo_393712.main := by
  intro G _ _ v hv k ξ η
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft k⁻¹) (fun l => star (ξ l) * η l))
  apply Finset.sum_congr rfl
  intro l _
  have h : star (v (l⁻¹, k)) * v (l⁻¹, k) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hv]
    simp
  unfold twistedLeftReg
  rw [star_mul, mul_assoc, ← mul_assoc (star (v (l⁻¹, k))), h, one_mul]
  rfl
