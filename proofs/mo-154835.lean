import OMAStatements.S_mo_154835
import Mathlib

/-!
Characteristic functions: charFun μ (r • w) is the characteristic function of the pushforward
of μ by x ↦ ⟪x, w⟫ evaluated at r, so charFun μ and charFun ν agree on the dense set of
multiples of vectors of D. Both are continuous, hence equal, and `Measure.ext_of_charFun`
gives μ = ν.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_154835.main := by
  intro n D hD μ ν _ _ h
  have key : ∀ (m : Measure (OMA.S_mo_154835.E n)) (w : OMA.S_mo_154835.E n) (r : ℝ),
      charFun m (r • w) = charFun (m.map (fun x => inner ℝ x w)) r := by
    intro m w r
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1 with x
    simp only [inner_smul_right, RCLike.inner_apply, conj_trivial]
  apply Measure.ext_of_charFun
  refine Continuous.ext_on hD continuous_charFun continuous_charFun ?_
  rintro v ⟨w, hw, r, rfl⟩
  rw [key μ w r, key ν w r, h w hw]
