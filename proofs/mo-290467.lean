import OMAStatements.S_mo_290467
import Mathlib

/-!
Compactness turns arbitrarily accurate probes in a ball into an exact
solution in its closure. Rational density supplies the next centre.
The geometric step bounds telescope and the closed solution set
contains the limit. The argument works for every family of patterns.
-/

open scoped Matrix.Norms.Operator in
open OMA.S_mo_290467 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_290467.main := by
  intro n a b G _ _
  have solve (W : Patterns) : answer a b G W := by
    have cont {m : ℕ} (w : Fin m → Bool) : Continuous (product a b w) := by
      unfold product
      generalize List.finRange m = l
      induction l with
      | nil => exact continuous_const
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (NormedSpace.exp_continuous.comp ((continuous_apply i).smul
          (continuous_const (y := if w i then a else b)))).mul ih
    have dense (m : ℕ) : DenseRange (probe m) := by
      have h := DenseRange.piMap (ι := Fin m)
        (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
      apply h.mono
      rintro _ ⟨q, rfl⟩
      exact ⟨Encodable.encode q, by
        funext i
        unfold probe
        rw [Encodable.encodek]
        rfl⟩
    have near {m : ℕ} {F : Times m → Mat n} (hf : Continuous F)
        {t c : Times m} {r : ℝ} (ht : F t = G) (hr : dist t c < r) : hit F G c r := by
      intro k
      obtain ⟨δ, hd, he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t))
        (1 / (k + 1 : ℝ)) (by positivity)
      obtain ⟨j, hj⟩ := (dense m).exists_dist_lt t (lt_min hd (sub_pos.mpr hr))
      rw [dist_comm, lt_min_iff] at hj
      refine ⟨j, ?_, ?_⟩
      · linarith [dist_triangle (probe m j) t c, hj.2]
      · rw [← ht, dist_comm]
        exact he hj.1
    have witness {m : ℕ} {F : Times m → Mat n} (hf : Continuous F)
        {c : Times m} {r : ℝ} (hh : hit F G c r) :
        ∃ t, dist t c ≤ r ∧ F t = G := by
      have cl := ((isCompact_closedBall c r).image hf).isClosed
      change G ∈ F '' Metric.closedBall c r
      apply cl.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hε)).exists
      obtain ⟨j, hj, he⟩ := hh k
      exact ⟨_, ⟨probe m j, Metric.mem_closedBall.mpr hj.le, rfl⟩, he.trans hk⟩
    have eq : lengths a b G W =
        {l | ∃ w ∈ W l, ∃ t : Times l, product a b w t = G} := by
      ext l
      constructor
      · rintro ⟨w, hw, R, hh⟩
        obtain ⟨t, _, ht⟩ := witness (cont w) hh
        exact ⟨w, hw, t, ht⟩
      · rintro ⟨w, hw, t, ht⟩
        obtain ⟨R, hR⟩ := exists_nat_gt (dist t 0)
        exact ⟨w, hw, R, near (cont w) ht (by simp only [radius, pow_zero, mul_one]; linarith)⟩
    refine ⟨eq, ?_, ?_⟩
    · intro h
      rw [eq]
      exact ⟨Nat.sInf_mem h, fun _ hx => Nat.sInf_le hx⟩
    intro m w _ R h
    let F := product a b w
    let c := centres F G R
    have hf : Continuous F := cont w
    have pos (k) : 0 < radius R k := by unfold radius; positivity
    have nextCentre (k : ℕ) (hk : hit F G (c k) (radius R k)) :
        dist (c k) (c (k+1)) < 2 * radius R k ∧ hit F G (c (k+1)) (radius R (k+1)) := by
      let S := {j : ℕ | dist (c k) (probe m j) < 2 * radius R k ∧
        hit F G (probe m j) (radius R (k+1))}
      have hs : S.Nonempty := by
        obtain ⟨t, ht, et⟩ := witness hf hk
        obtain ⟨j, hj⟩ := (dense m).exists_dist_lt t (lt_min (pos k) (pos (k+1)))
        rw [lt_min_iff] at hj
        refine ⟨j, ?_, near hf et hj.2⟩
        rw [dist_comm] at ht
        linarith [hj.1, dist_triangle (c k) t (probe m j)]
      have mem := Nat.sInf_mem hs
      unfold c
      rw [centres]
      exact mem
    have allhit (k) : hit F G (c k) (radius R k) := by
      induction k with
      | zero => exact h
      | succ k ih => exact (nextCentre k ih).2
    have bound (i j : ℕ) (le : i ≤ j) :
        dist (c i) (c j) ≤ 4 * (radius R i - radius R j) := by
      induction j, le using Nat.le_induction with
      | base => simp
      | succ j _ ih =>
        have e : radius R (j+1) = radius R j / 2 := by unfold radius; rw [pow_succ]; ring
        linarith [(nextCentre j (allhit j)).1, dist_triangle (c i) (c j) (c (j+1))]
    have lim : Tendsto (radius R) atTop (𝓝 0) := by
      change Tendsto (fun k : ℕ => (R + 1 : ℝ) * (1/2 : ℝ)^k) atTop (𝓝 0)
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (R+1 : ℝ)
    have ca : CauchySeq c := by
      apply cauchySeq_of_le_tendsto_0' (fun k => 4 * radius R k)
      · intro i j le
        linarith [bound i j le, pos j]
      · simpa only [mul_zero] using lim.const_mul 4
    obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete ca
    refine ⟨t, ?_, ht, ?_⟩
    · choose u hu eu using fun k => witness hf (allhit k)
      have tu : Tendsto u atTop (𝓝 t) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun k => (dist_triangle (u k) (c k) t).trans
            (add_le_add (hu k) le_rfl)) (by
              simpa only [add_zero] using lim.add (tendsto_iff_dist_tendsto_zero.mp ht))
      exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp tu)
        (show Tendsto (F ∘ u) atTop (𝓝 G) from by
          rw [show F ∘ u = fun _ => G from funext eu]
          exact tendsto_const_nhds)
    · intro k
      apply le_of_tendsto (tendsto_const_nhds.dist ht)
      filter_upwards [eventually_ge_atTop k] with j hj
      change dist (c k) (c j) ≤ _
      linarith [bound k j hj, pos j]
  exact ⟨solve _, solve _⟩
