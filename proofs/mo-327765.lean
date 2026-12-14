import OMAStatements.S_mo_327765
import Mathlib

/-!
Differentiate the exponential weight by the product rule and cancel its positive value.
Conversely the log ratio recovers the weight from any positive density.
-/

open OMA.S_mo_327765 in
theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  intro n X r dr hr
  have key (u : (Fin n → ℝ) → ℝ) (du : ∀ x, DifferentiableAt ℝ u x) :
      IsInvariantDensity (fun x => Real.exp (-u x) * r x) X ↔
      ∀ x, fderiv ℝ u x (X x) = volDiv r X x := by
    apply forall_congr'
    intro x
    have e := ((du x).hasFDerivAt.neg.exp.mul (dr x).hasFDerivAt).fderiv
    erw [e]
    simp only [Pi.neg_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, volDiv]
    rw [← sub_eq_iff_eq_add, eq_div_iff (hr x).ne']
    constructor
    · intro h
      apply mul_left_cancel₀ (Real.exp_pos (-u x)).ne'
      linear_combination -h
    · intro h
      linear_combination -Real.exp (-u x) * h
  refine ⟨key, ?_⟩
  constructor
  · rintro ⟨s,ds,hs,h⟩
    let u := fun x => -(Real.log (s x) - Real.log (r x))
    have du (x) : DifferentiableAt ℝ u x :=
      (((ds x).log (hs x).ne').sub ((dr x).log (hr x).ne')).neg
    refine ⟨u, du, (key u du).mp ?_⟩
    have e : (fun x => Real.exp (-u x) * r x) = s := by
      funext x
      simp only [u, neg_neg, Real.exp_sub, Real.exp_log (hs x), Real.exp_log (hr x), div_mul_cancel₀ _ (hr x).ne']
    rwa [e]
  · rintro ⟨u,du,h⟩
    exact ⟨_, fun x => (du x).neg.exp.mul (dr x),
      fun x => mul_pos (Real.exp_pos _) (hr x), (key u du).mpr h⟩
