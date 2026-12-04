import OMAStatements.S_mo_508133
import Mathlib

/-!
Counterexample: multiplication by X. It anticommutes with the reflection, and maps the even
polynomials bijectively onto the odd ones (an odd polynomial vanishes at 0, so it is X times an
even one), but it is not surjective on all polynomials since 1 is not a multiple of X.
-/

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508133.main) := by
  intro H
  have hσ : ∀ p : ℂ[X], OMA.S_mo_508133.σ p = p.comp (-X) := fun p => rfl
  have hanti : ∀ p : ℂ[X], OMA.S_mo_508133.σ (X * p) = -(X * OMA.S_mo_508133.σ p) := by
    intro p
    rw [hσ, hσ, mul_comp, X_comp, neg_mul]
  have hanti' : ∀ p, OMA.S_mo_508133.σ (LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p)
      = -(LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) (OMA.S_mo_508133.σ p)) := by
    intro p
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hanti]
  have hfix : ∀ p : OMA.S_mo_508133.fixed 1,
      OMA.S_mo_508133.σ (LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p.val)
        = C (-1) * LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p.val := by
    intro p
    have key : ∀ v : ℂ[X], OMA.S_mo_508133.σ v = C 1 * v →
        OMA.S_mo_508133.σ (X * v) = C (-1) * (X * v) := by
      intro v hv
      rw [hanti, hv, C_1, one_mul, C_neg, C_1, neg_one_mul]
    rw [LinearMap.mulLeft_apply]
    exact key p.val p.property
  have hbij : Function.Bijective (fun p : OMA.S_mo_508133.fixed 1 =>
      (⟨LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p.val, hfix p⟩ :
        OMA.S_mo_508133.fixed (-1))) := by
    constructor
    · intro p q hpq
      have h1 : LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p.val
          = LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) q.val := congrArg Subtype.val hpq
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at h1
      exact Subtype.ext (mul_left_cancel₀ X_ne_zero h1)
    · intro q
      have key2 : ∀ v : ℂ[X], OMA.S_mo_508133.σ v = C (-1) * v → OMA.S_mo_508133.σ v = -v := by
        intro v hv
        rw [hv, C_neg, C_1, neg_one_mul]
      have hq : OMA.S_mo_508133.σ q.val = -q.val := key2 q.val q.property
      have h0 : q.val.coeff 0 = 0 := by
        have h2 := congrArg (eval 0) hq
        rw [hσ] at h2
        simp only [eval_comp, eval_neg, eval_X, neg_zero] at h2
        rw [← coeff_zero_eq_eval_zero] at h2
        linear_combination h2 / 2
      obtain ⟨p, hp⟩ := X_dvd_iff.mpr h0
      have hpσ : OMA.S_mo_508133.σ p = C 1 * p := by
        rw [hp, hanti, neg_inj] at hq
        rw [C_1, one_mul]
        exact mul_left_cancel₀ X_ne_zero hq
      refine ⟨⟨p, hpσ⟩, Subtype.ext ?_⟩
      show LinearMap.mulLeft OMA.S_mo_508133.A (X : ℂ[X]) p = q.val
      rw [LinearMap.mulLeft_apply, hp]
  obtain ⟨r, hr⟩ := (H _ hanti' hfix hbij).2 1
  rw [LinearMap.mulLeft_apply] at hr
  have h3 := congrArg (eval 0) hr
  rw [eval_mul, eval_X, zero_mul, eval_one] at h3
  exact zero_ne_one h3
