import OMAStatements.S_mo_489123
import Mathlib

/-!
The entire ambient space is meagre. Each fixed support bound is closed,
and a sufficiently small smooth bump translation escaping to infinity breaks
the bound while eventually preserving all derivatives on each compact set.
-/

open OMA.S_mo_489123 Filter Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_489123.main := by
  intro d k _
  let S (n : ℕ) := {f : CompactDiff d k | ∀ x, (n : ℝ) ≤ ‖x‖ → f.homeomorph x = x}
  have bound : ∀ K : Set (Space d), IsCompact K → ∃ n : ℕ, ∀ x ∈ K, ‖x‖ < (n : ℝ) := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, fun x hx => lt_trans (by simpa [Metric.mem_ball] using hr hx) hn⟩
  suffices IsMeagre (⋃ n, S n) by
    apply this.mono
    intro f _
    obtain ⟨K, hK, hf⟩ := f.support
    obtain ⟨n, hn⟩ := bound K hK
    exact Set.mem_iUnion.mpr ⟨n, fun x hx => hf x fun h => (hn x h).not_ge hx⟩
  apply isMeagre_iUnion
  intro n
  have hc : IsClosed (S n) := by
    have ct : Continuous (topologyData (d := d) (k := k)) := continuous_induced_dom
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (ct.fst.eval (continuous_const (y := x))) continuous_const
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, hc.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro f hf
  have hs : f ∈ S n := interior_subset hf
  have perturb (m : ℕ) : ∃ g : CompactDiff d k, g ∉ S n ∧
      ∀ x : Space d, ‖x‖ < (m : ℝ) → ⇑g.homeomorph =ᶠ[𝓝 x] ⇑f.homeomorph := by
    obtain ⟨z, hz⟩ := exists_norm_eq (Space d) (show 0 ≤ (m : ℝ) + n + 3 by positivity)
    let b : ContDiffBump z := ⟨1, 2, by norm_num, by norm_num⟩
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
      (b.contDiff (n := 1)) (by simp)
    obtain ⟨v, hv⟩ := exists_norm_eq (Space d) (show 0 ≤ ((L : ℝ) + 1)⁻¹ by positivity)
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; positivity)
    let u : Space d → Space d := fun x => b x • v
    let c := L * ‖v‖₊
    have hsmall : c < 1 := by
      change L * ‖v‖₊ < 1
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, coe_nnnorm, hv,
        ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    have hl : LipschitzWith c u := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [u, c, dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm]
      calc
        _ ≤ ((L : ℝ) * ‖x - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (by simpa only [dist_eq_norm] using hL.dist_le_mul x y) (norm_nonneg _)
        _ = _ := by ring
    let e := ContinuousLinearEquiv.refl ℝ (Space d)
    have small : Subsingleton (Space d) ∨ c < ‖(e.symm : Space d →L[ℝ] Space d)‖₊⁻¹ := by
      right
      change c < ‖ContinuousLinearMap.id ℝ (Space d)‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]
    have ha : ApproximatesLinearOn (fun x => x + u x) (e : Space d →L[ℝ] Space d) Set.univ c := by
      intro x _ y _
      change ‖x + u x - (y + u y) - (x - y)‖ ≤ _
      rw [show x + u x - (y + u y) - (x - y) = u x - u y by abel]
      simpa only [dist_eq_norm] using hl.dist_le_mul x y
    let a := ApproximatesLinearOn.toHomeomorph (f' := e) (fun x => x + u x) ha small
    have au (x : Space d) : a x = x + u x := rfl
    have hu : ContDiff ℝ (1 : WithTop ℕ∞) u := b.contDiff.smul contDiff_const
    have hd (x : Space d) : ∃ D : Space d ≃L[ℝ] Space d,
        HasFDerivAt a (D : Space d →L[ℝ] Space d) x := by
      let T := ContinuousLinearMap.id ℝ (Space d) + fderiv ℝ u x
      have ht : ApproximatesLinearOn T (e : Space d →L[ℝ] Space d) Set.univ c := by
        intro y _ w _
        rw [← map_sub]
        change ‖(y - w) + fderiv ℝ u x (y - w) - (y - w)‖ ≤ _
        rw [add_sub_cancel_left]
        exact ((fderiv ℝ u x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))
      have bij : Function.Bijective T := (ApproximatesLinearOn.toHomeomorph (f' := e) T ht small).bijective
      refine ⟨(LinearEquiv.ofBijective T.toLinearMap bij).toContinuousLinearEquiv, ?_⟩
      exact (hasFDerivAt_id x).add ((hu.differentiable (by simp) x).hasFDerivAt)
    choose D hD using hd
    have ad : ContDiff ℝ (k : WithTop ℕ∞) (⇑a) := contDiff_id.add (b.contDiff.smul contDiff_const)
    have ai := a.contDiff_symm (f₀' := D) hD ad
    have fix (x : Space d) (hx : 2 ≤ dist x z) : a x = x := by
      rw [au, show u x = 0 by simp [u, b.zero_of_le_dist (show b.rOut ≤ dist x z from hx)], add_zero]
    have supp : ∃ K : Set (Space d), IsCompact K ∧ ∀ x ∉ K, f.homeomorph (a x) = x := by
      obtain ⟨K, hK, h⟩ := f.support
      refine ⟨K ∪ Metric.closedBall z 2, hK.union (isCompact_closedBall _ _), fun x hx => ?_⟩
      rw [fix x (le_of_not_ge fun h' => hx (Or.inr (Metric.mem_closedBall.mpr h')))]
      exact h x fun h' => hx (Or.inl h')
    refine ⟨⟨a.trans f.homeomorph, f.smooth.comp ad, ai.comp f.smooth_symm, supp⟩, ?_, ?_⟩
    · intro hg
      have hn : (n : ℝ) ≤ ‖z‖ := by rw [hz]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have he : a z = z := f.homeomorph.injective ((hg z hn).trans (hs z hn).symm)
      rw [au, add_eq_left] at he
      exact hv0 (by simpa [u, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] using he)
    · intro x hx
      filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := (m : ℝ)))).mem_nhds hx] with y hy
      change f.homeomorph (a y) = f.homeomorph y
      apply congrArg f.homeomorph
      apply fix
      have hh := dist_triangle z y 0
      rw [dist_zero_right, dist_comm z y, dist_zero_right] at hh
      change ‖y‖ < (m : ℝ) at hy
      linarith [Nat.cast_nonneg (α := ℝ) n]
  choose g hg he using perturb
  have lim : Tendsto g atTop (𝓝 f) := by
    rw [nhds_induced, tendsto_comap_iff]
    change Tendsto (fun m => (forwardMap (g m), derivativeMap (g m))) atTop
      (𝓝 (forwardMap f, derivativeMap f))
    apply Tendsto.prodMk_nhds
    · apply ContinuousMap.tendsto_nhds_compactOpen.mpr
      intro K hK U _ hU
      obtain ⟨r, hr⟩ := bound K hK
      filter_upwards [eventually_ge_atTop r] with m hm x hx
      change (g m).homeomorph x ∈ U
      rw [(he m x ((hr x hx).trans_le (Nat.cast_le.mpr hm))).eq_of_nhds]
      exact hU hx
    · apply tendsto_pi_nhds.mpr
      intro j
      apply ContinuousMap.tendsto_nhds_compactOpen.mpr
      intro K hK U _ hU
      obtain ⟨r, hr⟩ := bound K hK
      filter_upwards [eventually_ge_atTop r] with m hm x hx
      change iteratedFDeriv ℝ (j.val + 1) (g m).homeomorph x ∈ U
      rw [((he m x ((hr x hx).trans_le (Nat.cast_le.mpr hm))).iteratedFDeriv
        (𝕜 := ℝ) (j.val + 1)).eq_of_nhds]
      exact hU hx
  obtain ⟨m, hm⟩ := (lim.eventually (mem_interior_iff_mem_nhds.mp hf)).exists
  exact hg m hm
