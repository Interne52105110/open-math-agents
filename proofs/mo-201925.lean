import OMAStatements.S_mo_201925
import Mathlib

/-!
The centered function integrates to zero over a period. Its primitive
gains one derivative, and subtracting the smooth part recovers that
primitive up to scaling. Bound the finitely many derivatives on one period.
-/

open OMA.S_mo_201925 in
theorem OMA.solution : type_of% @OMA.S_mo_201925.main := by
  intro k f σ pf hf ps hs
  let T := 2 * Real.pi
  have ht : 0 < T := by unfold T; positivity
  let g := fun x => f x - avg f
  let F := fun x => ∫ t in (0 : ℝ)..x, g t
  have cg : Continuous g := hf.continuous.sub continuous_const
  have pg : Function.Periodic g T := fun x => sub_left_inj.mpr (pf x)
  have pF : Function.Periodic F T := by
    have hz : (∫ t in (0 : ℝ)..T, g t) = 0 := by
      unfold g
      rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      change (∫ t in (0 : ℝ)..T, f t) - T * (T⁻¹ * ∫ t in (0 : ℝ)..T, f t) = 0
      rw [mul_inv_cancel_left₀ ht.ne', sub_self]
    intro x
    unfold F
    rw [pg.intervalIntegral_add_eq_add 0 x (fun a b => cg.intervalIntegrable a b),
      zero_add, hz, add_zero]
  have dh (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have df : Differentiable ℝ F := fun x => (dh x).differentiableAt
  have de : deriv F = g := funext fun x => (dh x).deriv
  have cf : ContDiff ℝ (k + 1 : ℕ) F := by
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv, de]
    exact ⟨df, by simp, hf.sub contDiff_const⟩
  have cs (n : ℕ) : ContDiff ℝ n σ := hs.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))
  constructor
  · intro ε he
    refine ⟨?_, (cs (k+1)).add (contDiff_const.mul cf), ?_, ?_⟩
    · intro x
      change σ (x + T) + ε * F (x + T) = σ x + ε * F x
      rw [ps x, pF x]
    · intro h
      have hF : ContDiff ℝ (k + 2 : ℕ) F := by
        have eq : F = fun x => ε⁻¹ * (petruninSmooth σ ε f x - σ x) := by
          funext x
          change F x = ε⁻¹ * (σ x + ε * F x - σ x)
          rw [add_sub_cancel_left, inv_mul_cancel_left₀ he]
        rw [eq]
        exact contDiff_const.mul (h.sub (cs _))
      rw [show k + 2 = k + 1 + 1 by rfl, Nat.cast_add_one, contDiff_succ_iff_deriv, de] at hF
      have eq : f = fun x => g x + avg f := funext fun x => (sub_add_cancel _ _).symm
      rw [eq]
      exact hF.2.2.add contDiff_const
    · intro h
      have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
        contDiff_infty_iff_deriv.mpr ⟨df, de.symm ▸ (show ContDiff ℝ (⊤ : ℕ∞) g from
          h.sub contDiff_const)⟩
      exact hs.add (contDiff_const.mul hF)
  · intro δ hd close
    have bound (j : ℕ) (hj : j ≤ k) : ∃ C : ℝ, ∀ x, |iteratedDeriv j F x| ≤ C := by
      have cj : ContDiff ℝ j F := cf.of_le (by exact_mod_cast hj.trans (Nat.le_succ k))
      have pj : Function.Periodic (iteratedDeriv j F) T := by
        have eq := iteratedDeriv_comp_add_const j F T
        rw [show (fun z => F (z + T)) = F from funext pF] at eq
        exact fun x => congrFun eq.symm x
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + T)).exists_bound_of_continuousOn
        (cj.continuous_iteratedDeriv' j).continuousOn
      refine ⟨C, fun x => ?_⟩
      obtain ⟨y, hy, eq⟩ := pj.exists_mem_Ico ht x 0
      rw [eq, ← Real.norm_eq_abs]
      exact hC y ⟨hy.1, hy.2.le⟩
    choose C hC using fun i : Fin (k+1) => bound i.val (Nat.le_of_lt_succ i.isLt)
    obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
    let M := max B 1
    have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨δ / 2 / M, by positivity, ?_⟩
    intro ε _ he j hj x
    have cj : ContDiff ℝ j F := cf.of_le (by exact_mod_cast hj.trans (Nat.le_succ k))
    have le : |iteratedDeriv j F x| ≤ M :=
      (hC ⟨j, Nat.lt_succ_of_le hj⟩ x).trans
        ((hB ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩).trans (le_max_left _ _))
    have lt : |ε * iteratedDeriv j F x| < δ / 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (abs_nonneg _)) ((lt_div_iff₀ hm).mp he)
    change |iteratedDeriv j (σ + fun y => ε * F y) x - iteratedDeriv j f x| < δ
    have ce : ContDiff ℝ j (fun y => ε * F y) := contDiff_const.mul cj
    rw [iteratedDeriv_add (cs j).contDiffAt ce.contDiffAt,
      iteratedDeriv_const_mul_field, add_sub_right_comm]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [close j hj x])
