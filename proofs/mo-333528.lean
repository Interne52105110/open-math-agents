import OMAStatements.S_mo_333528
import Mathlib

/-!
At each integer, evaluation minus derivative annihilates the range.
Disjoint smooth bumps give a family dual to these functionals and
hence infinitely many independent quotient classes.
-/

open Filter in
open OMA.S_mo_333528 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333528.main) := by
  intro h
  let B (i : ℕ) : ContDiffBump (i : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let v (i : ℕ) : C1 := ⟨B i, (B i).contDiff⟩
  have diff (f : C1) (x : ℝ) : DifferentiableAt ℝ f.val x :=
    (show ContDiff ℝ (⊤ : ℕ∞) f.val from f.property).differentiable (by simp) x
  let L (i : ℕ) : C1 →ₗ[ℝ] ℝ := {
    toFun := fun f => f.val i - deriv f.val i
    map_add' := by
      intro f g
      change f.val i + g.val i - deriv (f.val + g.val) i = _ + _
      rw [deriv_add (diff f i)
        (diff g i)]
      ring
    map_smul' := by
      intro c f
      change c * f.val i - deriv (fun x => c * f.val x) i =
        c * (f.val i - deriv f.val i)
      rw [deriv_const_mul c (diff f i)]
      ring }
  have kill (i : ℕ) (f : C1) (hf : f ∈ LinearMap.range d0) : L i f = 0 := by
    obtain ⟨g, rfl⟩ := hf
    change deriv g.val i - deriv (deriv g.val) i = 0
    rw [g.property.2, g.property.2, sub_self]
  have dual (i j : ℕ) : L i (v j) = if j = i then 1 else 0 := by
    change B j i - deriv (B j) (i : ℝ) = _
    split_ifs with he
    · subst j
      have e : (B i : ℝ → ℝ) =ᶠ[nhds (i : ℝ)] (fun _ => 1) := (B i).eventuallyEq_one
      rw [e.eq_of_nhds, e.deriv_eq, deriv_const, sub_zero]
    · have hd : (B j).rOut < dist (i : ℝ) (j : ℝ) := by
        change (1 : ℝ)/2 < _
        rw [Real.dist_eq]
        rcases lt_or_gt_of_ne he with hlt | hlt
        · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [le_abs_self ((i : ℝ) - j)]
        · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [neg_le_abs ((i : ℝ) - j)]
      have e : (B j : ℝ → ℝ) =ᶠ[nhds (i : ℝ)] (fun _ => 0) := by
        filter_upwards [(continuous_id.dist (continuous_const (y := (j : ℝ)))).continuousAt.eventually
          (Ioi_mem_nhds hd)] with x hx
        exact (B j).zero_of_le_dist (le_of_lt hx)
      rw [e.eq_of_nhds, e.deriv_eq, deriv_const, sub_zero]
  let w := fun i => (LinearMap.range d0).mkQ (v i)
  have li : LinearIndependent ℝ w := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hz : (LinearMap.range d0).mkQ (∑ j ∈ s, g j • v j) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    have hh := kill i _ hz
    simpa [map_sum, dual, hi] using hh
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) w li
