import OMAStatements.S_mo_307722
import Mathlib

/-!
Use a diagonal inclusion on real square summable sequences, with arbitrarily
large gaps between successive weights. Along a path the second operators are
uniformly bounded. At a sufficiently large odd gap their leading square blocks
must be invertible, contradicting the determinant signs for minus and plus identity.
-/

open OMA.S_mo_307722 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  classical
  intro claim
  let E := fun _ : ℕ => ℝ
  let H : Type := lp E 2
  let S : ℕ → ℝ →L[ℝ] H := lp.singleContinuousLinearMap ℝ E 2
  let P : ℕ → H →L[ℝ] ℝ := lp.evalCLM ℝ E 2
  have ps (i k : ℕ) (r : ℝ) : P i (S k r) = if i = k then r else 0 := by
    change lp.single (E := E) 2 k r i = _
    simp [lp.single_apply, Pi.single_apply]
  have sep : TopologicalSpace.SeparableSpace H := by
    let F (s : Finset ℕ) (x : ℕ → ℝ) : H := ∑ i ∈ s, S i (x i)
    apply TopologicalSpace.isSeparable_univ_iff.mp
    have hs : TopologicalSpace.IsSeparable (⋃ s, Set.range (F s)) :=
      .iUnion fun s => TopologicalSpace.isSeparable_range (by unfold F; fun_prop)
    apply hs.closure.mono
    intro x _
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
    exact Eventually.of_forall fun s => Set.mem_iUnion.mpr ⟨s, x, rfl⟩
  have inf : ¬ FiniteDimensional ℝ H := by
    intro h
    have li : LinearIndependent ℝ (fun i => S i 1) := by
      rw [linearIndependent_iff']
      intro s f hf i hi
      have he := congrArg (P i) hf
      simpa [map_sum, ps, hi] using he
    have := li.finite
    exact not_finite ℕ
  let w (i : ℕ) := (1 / 2 : ℝ) ^ (i * i)
  have wp (i) : 0 < w i := by unfold w; positivity
  have wa : Antitone w := by
    intro a b hab
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul hab hab)
  let T (i : ℕ) := w i • (S i).comp (P i)
  have ts : Summable T := by
    apply Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖w i • lp.single (E := E) 2 i (x i)‖ ≤ _
    rw [norm_smul, lp.norm_single (by norm_num), Real.norm_of_nonneg (wp i).le]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith : i ≤ i*i))
      (lp.norm_apply_le_norm (by norm_num) x i) (norm_nonneg _) (by positivity)
  let j := ∑' i, T i
  have jc : IsCompactOperator j := by
    apply isCompactOperator_of_tendsto ts.hasSum
    apply Eventually.of_forall
    intro s
    induction s using Finset.induction_on with
    | empty => simp [isCompactOperator_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (((isCompactOperator_of_locallyCompactSpace_rng (S i)).comp_clm (P i)).smul
        (w i)).add ih
  have jp (x : H) (i : ℕ) : P i (j x) = w i * P i x := by
    have h := (P i).hasSum ((ContinuousLinearMap.apply ℝ H x).hasSum ts.hasSum)
    refine h.unique ?_
    convert! hasSum_ite_eq i (w i * P i x) using 1
    ext k
    change P i (w k • S k (P k x)) = _
    rw [map_smul, ps]
    by_cases hk : i = k
    · subst k
      simp
    · simp [hk, Ne.symm hk]
  have ji : Function.Injective j := by
    intro x y he
    apply lp.ext
    funext i
    exact mul_left_cancel₀ (wp i).ne' ((jp x i).symm.trans ((congrArg (P i) he).trans (jp y i)))
  have jd : DenseRange j := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
    apply Eventually.of_forall
    intro s
    refine ⟨∑ i ∈ s, S i (x i / w i), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply lp.ext
    funext k
    change P k (j (S i _)) = P k (S i (x i))
    rw [jp, ps, ps]
    split
    · subst k
      exact mul_div_cancel₀ _ (wp i).ne'
    · exact mul_zero _
  have pc := claim H H inf j ji jd jc
  let I := ContinuousLinearMap.id ℝ H
  let a : RelativeGroup j := ⟨(-I, -I), by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isometry_neg
    · exact fun y => ⟨-y, neg_neg y⟩
    · exact ⟨fun _ _ h => neg_injective h, fun y => ⟨-y, neg_neg y⟩⟩
    · ext x
      simp [I]⟩
  let b : RelativeGroup j := ⟨(I, I), isometry_id, Function.surjective_id,
    Function.bijective_id, rfl⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  let B := fun t => (γ t).val.2
  have cb : Continuous B := γ.continuous.subtype_val.snd
  obtain ⟨C, hC⟩ := isCompact_range cb.norm |>.bddAbove
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  let n := 2*k+1
  have gap : w n * C < w (n-1) := by
    have e : n*n = (n-1)*(n-1) + (2*(2*k)+1) := by unfold n; simp; ring
    unfold w
    rw [e, pow_add, mul_assoc]
    apply mul_lt_of_lt_one_right (by positivity)
    rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hk.trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  let M (t) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i l => P i.val (B t (S l.val 1))
  have cm : Continuous fun t => (M t).det := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i l
    exact (P i.val).continuous.comp (cb.clm_apply continuous_const)
  have m0 : M 0 = -1 := by
    ext i l
    simp [M, B, a, I, ps, Matrix.one_apply, Fin.val_inj]
  have m1 : M 1 = 1 := by
    ext i l
    simp [M, B, b, I, ps, Matrix.one_apply, Fin.val_inj]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
    cm.continuousOn (show (0 : ℝ) ∈ Set.Icc (M 0).det (M 1).det by
      rw [m0, m1, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      norm_num [n, pow_add, pow_mul])
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  let x := ∑ i : Fin n, v i • S i.val 1
  have px (i : Fin n) : P i.val x = v i := by
    simp [x, map_sum, ps, Fin.val_inj]
  have nx : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro hx
    apply hv
    funext i
    change v i = 0
    rw [← px, hx, map_zero]
  have py (i : Fin n) : P i.val (B t x) = 0 := by
    have hi := congrFun he i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hi
    simpa only [x, map_sum, map_smul, smul_eq_mul, mul_comm] using hi
  have mono (u z : H) (h : ∀ i, ‖P i u‖ ≤ ‖P i z‖) : ‖u‖ ≤ ‖z‖ := by
    have h2 : 0 < (2 : ENNReal).toReal := by norm_num
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2).mp
      (hasSum_le (fun i => Real.rpow_le_rpow (norm_nonneg _) (h i) h2.le)
        (lp.hasSum_norm h2 u) (lp.hasSum_norm h2 z))
  have low : ‖w (n-1) • x‖ ≤ ‖j x‖ := by
    apply mono
    intro i
    rw [map_smul, jp, norm_smul, norm_mul, Real.norm_of_nonneg (wp _).le,
      Real.norm_of_nonneg (wp _).le]
    by_cases h : i < n
    · exact mul_le_mul_of_nonneg_right (wa (by omega)) (norm_nonneg _)
    · have hzero : P i x = 0 := by
        simp [x, map_sum, ps, show ∀ l : Fin n, i ≠ l.val from fun l => by omega]
      simp [hzero]
  have high : ‖j (B t x)‖ ≤ ‖w n • B t x‖ := by
    apply mono
    intro i
    rw [jp, map_smul, norm_smul, norm_mul, Real.norm_of_nonneg (wp _).le,
      Real.norm_of_nonneg (wp _).le]
    by_cases h : i < n
    · rw [show P i (B t x) = 0 from py ⟨i,h⟩]
      simp
    · exact mul_le_mul_of_nonneg_right (wa (by omega)) (norm_nonneg _)
  have iso : ‖j (B t x)‖ = ‖j x‖ := by
    change ‖(j.comp (γ t).val.2) x‖ = _
    rw [← (γ t).property.2.2.2, ContinuousLinearMap.comp_apply]
    simpa only [map_zero, dist_zero_right] using (γ t).property.1.dist_eq (j x) 0
  rw [norm_smul, Real.norm_of_nonneg (wp _).le] at low
  rw [iso, norm_smul, Real.norm_of_nonneg (wp _).le] at high
  have bound := (B t).le_of_opNorm_le (show ‖B t‖ ≤ C from hC ⟨t,rfl⟩) x
  have bad := low.trans (high.trans (mul_le_mul_of_nonneg_left bound (wp n).le))
  rw [← mul_assoc] at bad
  exact (not_lt_of_ge bad) (mul_lt_mul_of_pos_right gap nx)
