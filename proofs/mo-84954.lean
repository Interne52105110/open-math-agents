import OMAStatements.S_mo_84954
import Mathlib

/-!
The directional derivative defining `variation` is computed by the chain and product rules.
Then the second component of the bracket is the curvature plus symmetric Christoffel terms.
Expanding the Nijenhuis tensor with `J`, its two components are sums of curvature values
and differences of symmetric terms, so it vanishes exactly when the curvature does
(take both vertical parts zero for the converse).
-/

open OMA.S_mo_84954 in
theorem OMA.solution : type_of% @OMA.S_mo_84954.main := by
  intro E _ _ Γ x hΓ hs
  have hvar : ∀ (v : E) (p q : E × E), variation Γ x v p q =
      -(fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v)) := by
    intro v p q
    have h1 : HasDerivAt (fun t : ℝ => x + t • p.1) p.1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const p.1).const_add x
    have h2 : HasDerivAt (fun t : ℝ => Γ (x + t • p.1)) (fderiv ℝ Γ x p.1) 0 := by
      have h := HasFDerivAt.comp_hasDerivAt_of_eq (l := Γ) 0 hΓ.hasFDerivAt h1 (by simp)
      exact h
    have h3 : HasDerivAt (fun t : ℝ => Γ (x + t • p.1) q.1) (fderiv ℝ Γ x p.1 q.1) 0 := by
      simpa using h2.clm_apply (hasDerivAt_const (0:ℝ) q.1)
    have h4 : HasDerivAt (fun t : ℝ => v + t • (p.2 - Γ x p.1 v)) (p.2 - Γ x p.1 v) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (p.2 - Γ x p.1 v)).const_add v
    have h5 : HasDerivAt (fun t : ℝ => q.2 - Γ (x + t • p.1) q.1 (v + t • (p.2 - Γ x p.1 v)))
        (-(fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v))) 0 := by
      simpa using (h3.clm_apply h4).const_sub q.2
    exact h5.deriv
  constructor
  · intro h X Y v
    have e := congrArg Prod.snd (h v (Y, 0) (X, 0))
    simp [nij, bracket, J, hvar] at e
    rw [curvature]
    linear_combination (norm := module) -e
  · intro h v p q
    have hK : ∀ a b : E, fderiv ℝ Γ x a b v - fderiv ℝ Γ x b a v +
        Γ x a (Γ x b v) - Γ x b (Γ x a v) = 0 := fun a b => h a b v
    refine Prod.ext ?_ ?_
    · simp [nij, bracket, J, hvar]
      linear_combination (norm := module)
        -hK q.1 p.2 - hK q.2 p.1 + hs p.1 q.1 + hs q.2 p.2
    · simp [nij, bracket, J, hvar]
      linear_combination (norm := module)
        hK q.2 p.2 - hK q.1 p.1 + hs q.1 p.2 + hs q.2 p.1
