import OMAStatements.S_mo_388985
import Mathlib

/-!
The starred field is the negative exterior derivative of V.
Both currents therefore vanish by the square-zero identity.
-/

open OMA.S_mo_388985 in
theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  intro U hU star hs A V hA hV F Ke Km ha hv hm he
  have zeroD (W : Form 1) (hw : ContDiffOn ℝ 2 W U) (x : Spacetime) (hx : x ∈ U) :
      extDerivWithin (extDerivWithin W U) U x = 0 :=
    extDerivWithin_extDerivWithin_apply (hw x hx) (by simp) hU.uniqueDiffOn
      (subset_closure (by rwa [hU.interior_eq])) hx
  constructor
  · have eq : Set.EqOn (fun y => star y (F y)) ((-1 : ℝ) • extDerivWithin V U) U := by
      intro y hy
      simp only [hv hy, hs y hy, Pi.smul_apply, neg_one_smul]
    intro x hx
    rw [← he hx, extDerivWithin_congr' eq hx, extDerivWithin_smul _ _ (hU.uniqueDiffOn x hx),
      zeroD V hV x hx, smul_zero]
    rfl
  · intro x hx
    rw [← hm hx, extDerivWithin_congr' ha hx]
    exact zeroD A hA x hx
