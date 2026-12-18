import OMAStatements.S_mo_355261
import Mathlib

/-!
At exponent three halves the radial flux admits the zero solution.
Any smooth replacement would be locally Lipschitz at zero, whereas
coercivity forces its norm to be at least the square root of the radius.
-/

open OMA.S_mo_355261 MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355261.main) := by
  intro h
  let A : Flux 1 := fun _ x => (Real.sqrt ‖x‖ / ‖x‖) • x
  have hp (r : ℝ) (hr : 0 ≤ r) : r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' hr (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hb : StructureBounds (Set.univ ×ˢ Set.Ioo 0 3) (3/2) 1 1 A := by
    intro z _ x
    rw [one_mul, one_mul, hp _ (norm_nonneg _), show (3/2 : ℝ) - 1 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow]
    by_cases hx : x = 0
    · simp [hx, A]
    have hn := norm_pos_iff.mpr hx
    unfold A
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt ‖x‖ / ‖x‖),
      div_mul_cancel₀ _ hn.ne', sq, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
    exact ⟨le_rfl, le_rfl⟩
  have hw : WeakSolution Set.univ 0 3 (3/2) A 0 0 := by
    refine ⟨?_, MemLp.zero, MemLp.zero, ?_, ?_, ?_⟩
    · intro t _
      refine ⟨MemLp.zero, ?_⟩
      simp
      exact tendsto_const_nhds
    · filter_upwards with t
      intro i φ _
      simp
    · simp [A]
      exact locallyIntegrableOn_zero
    · intro φ _
      simp [A]
  have hm : Measurable (Function.uncurry A) := by
    change Measurable (fun p : SpaceTime 1 × Space 1 => (Real.sqrt ‖p.2‖ / ‖p.2‖) • p.2)
    fun_prop
  obtain ⟨B, _, hB, _⟩ := h 1 (by decide) Set.univ isOpen_univ 3 (by norm_num)
    (3/2) (by norm_num) 1 1 one_pos one_pos A 0 0 hm hb hw (Metric.ball 0 1)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos) (isCompact_closedBall _ _ |>.of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall) (Set.subset_univ _)
    1 2 one_pos (by norm_num) (by norm_num)
  let z : SpaceTime 1 := (0,1)
  have hz : z ∈ (Set.univ ×ˢ Set.Ioo (0 : ℝ) 3) := ⟨Set.mem_univ _, one_pos, by norm_num [z]⟩
  have hc : ContDiffAt ℝ 1 (Function.uncurry (B 0)) (z,0) :=
    ((hB 0).1.contDiffAt (((isOpen_univ.prod isOpen_Ioo).prod isOpen_univ).mem_nhds
      ⟨hz, Set.mem_univ _⟩)).of_le (by simp)
  obtain ⟨K,s,hs,hL⟩ := hc.exists_lipschitzOnWith
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨t,ht,hte⟩ := exists_between (show (0 : ℝ) < min ε (1 / ((K : ℝ)^2 + 1)) by positivity)
  obtain ⟨x,hx⟩ := exists_norm_eq (Space 1) ht.le
  have hd : dist (z,x) (z,(0 : Space 1)) = t := by simp [Prod.dist_eq, hx, ht.le]
  have hl := hL.dist_le_mul (z,x) (he (Metric.mem_ball.mpr (hd.trans_lt (lt_min_iff.mp hte).1)))
    (z,0) (mem_of_mem_nhds hs)
  have h0 := ((hB 0).2.1 z hz 0).2
  rw [norm_zero, Real.zero_rpow (by norm_num : (3/2 : ℝ) - 1 ≠ 0), mul_zero,
    norm_le_zero_iff] at h0
  change dist (B 0 z x) (B 0 z 0) ≤ _ at hl
  rw [h0, dist_zero_right, hd] at hl
  have hi := ((hB 0).2.1 z hz x).1
  rw [one_mul, hx, hp t ht.le] at hi
  have hu := (le_abs_self (inner ℝ (B 0 z x) x)).trans
    (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (B 0 z x) x :
      |inner ℝ (B 0 z x) x| ≤ ‖B 0 z x‖ * ‖x‖)
  rw [hx] at hu
  have hlt := (le_of_mul_le_mul_right (hi.trans hu) ht).trans hl
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg t) hlt 2
  rw [Real.sq_sqrt ht.le, mul_pow] at hsq
  have hk := (lt_div_iff₀ (by positivity : 0 < (K : ℝ)^2 + 1)).mp (lt_min_iff.mp hte).2
  nlinarith [mul_lt_mul_of_pos_right hk ht]
