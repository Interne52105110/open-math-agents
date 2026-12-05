import OMAStatements.S_mo_289317
import Mathlib

/-!
If x = S z then the normalized coordinates of x are the coordinates of z, which are square
summable, hence tend to zero. When infinitely many eigenvalues are positive, the normalized
coordinates of W t are independent standard Gaussians (variance t), so by the second
Borel-Cantelli lemma almost surely infinitely many of them have absolute value at least 1:
then W t is not in the range of S. When only finitely many eigenvalues are positive, an explicit
finite combination of basis vectors is a preimage. The equivalence follows from both parts.
-/

open Filter MeasureTheory ProbabilityTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  intro U Ω _ _ _ _ _ _ μ _ e ev _ S hS W hW
  have hinfpart : {i | 0 < ev i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ Set.range S := by
    intro hinf t ht
    let ψ : ℕ ↪ {i | 0 < ev i} := Set.Infinite.natEmbedding _ hinf
    let φ : ℕ → {i : ℕ // 0 < ev i} := fun n => ⟨(ψ n).1, (ψ n).2⟩
    have hφ : Function.Injective φ := by
      intro a b hab
      apply ψ.injective
      apply Subtype.ext
      exact congrArg Subtype.val hab
    have hφ' : Function.Injective (fun n => (φ n).1) := fun a b hab => hφ (Subtype.ext hab)
    let N : ℕ → Ω → ℝ := fun n ω => OMA.S_mo_289317.normalizedCoordinate e ev W (φ n).1 t ω
    let A : Set ℝ := {x | 1 ≤ |x|}
    have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
    have hNm : ∀ n, Measurable (N n) := by
      intro n
      have h1 : Measurable (fun x : U => e.repr x (φ n).1) := by
        have : (fun x : U => e.repr x (φ n).1) = fun x => inner ℝ (e (φ n).1) x := by
          funext x
          exact e.repr_apply_apply x _
        rw [this]
        exact (continuous_const.inner continuous_id).measurable
      show Measurable (fun ω => e.repr (W t ω) (φ n).1 / Real.sqrt (ev (φ n).1))
      exact (h1.comp (hW.measurable_eval t)).div_const _
    let s : ℕ → Set Ω := fun n => N n ⁻¹' A
    have hsm : ∀ n, MeasurableSet (s n) := fun n => hNm n hA
    have hind : iIndepFun N μ := (hW.independent_eval t).precomp hφ
    have hs : iIndepSet s μ := by
      rw [iIndepSet_iff_meas_biInter hsm]
      intro F
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) F (sets := fun _ => A)
        (fun _ _ => hA)
    have hlaw : ∀ n, μ (s n) = gaussianReal 0 t A := by
      intro n
      have := (hW.coordinate_brownian (φ n).1 (φ n).2).hasLaw_eval t
      exact this.measure_eq (p := fun x => 1 ≤ |x|) hA
    have hc : gaussianReal 0 t A ≠ 0 := by
      intro h0
      have htne : t ≠ 0 := ht.ne'
      have h1 : volume A = 0 := gaussianReal_absolutelyContinuous' 0 htne h0
      have h2 : Set.Ici (1 : ℝ) ⊆ A := fun x hx => le_trans hx (le_abs_self x)
      have h3 := measure_mono_null h2 h1
      rw [Real.volume_Ici] at h3
      exact ENNReal.top_ne_zero h3
    have hsum : ∑' n, μ (s n) = ⊤ := by
      simp only [hlaw]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hc
    have hlim := measure_limsup_eq_one hsm hs hsum
    have hae : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop := by
      refine (ae_iff_measure_eq (p := fun ω => ω ∈ limsup s atTop)
        (MeasurableSet.measurableSet_limsup hsm).nullMeasurableSet).2 ?_
      rw [measure_univ]
      exact hlim
    filter_upwards [hae] with ω hω
    rintro ⟨z, hz⟩
    rw [Filter.mem_limsup_iff_frequently_mem] at hω
    have hcoord : ∀ n, N n ω = e.repr z (φ n).1 := by
      intro n
      show e.repr (W t ω) (φ n).1 / Real.sqrt (ev (φ n).1) = e.repr z (φ n).1
      rw [← hz, hS]
      have : Real.sqrt (ev (φ n).1) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 (φ n).2)).ne'
      exact mul_div_cancel_left₀ _ this
    have hz0 : Tendsto (fun n => inner ℝ z (e (φ n).1) * inner ℝ (e (φ n).1) z) atTop (𝓝 0) := by
      have := (e.summable_inner_mul_inner z z).tendsto_cofinite_zero
      rw [← Nat.cofinite_eq_atTop]
      exact this.comp hφ'.tendsto_cofinite
    have hev := hz0.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, hn1, hn2⟩ := (hω.and_eventually hev).exists
    have h1 : 1 ≤ |e.repr z (φ n).1| := by
      rw [← hcoord n]
      exact hn1
    have h2 : inner ℝ z (e (φ n).1) * inner ℝ (e (φ n).1) z =
        e.repr z (φ n).1 * e.repr z (φ n).1 := by
      rw [e.repr_apply_apply, real_inner_comm (e (φ n).1) z]
    rw [h2] at hn2
    nlinarith [abs_mul_abs_self (e.repr z (φ n).1)]
  have hfinpart : {i | 0 < ev i}.Finite → ∀ᵐ ω ∂μ, ∀ t, W t ω ∈ Set.range S := by
    intro hfin
    filter_upwards [hW.zero_coordinates] with ω hω t
    refine ⟨∑ i ∈ hfin.toFinset, (e.repr (W t ω) i / Real.sqrt (ev i)) • e i, ?_⟩
    apply e.repr.injective
    ext j
    rw [hS, e.repr_apply_apply, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Set.Finite.mem_toFinset]
    split_ifs with hj
    · have : Real.sqrt (ev j) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 hj)).ne'
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ this]
    · have hz0 : ev j = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hj)
      rw [hω t j hz0]
  refine ⟨⟨fun h => ?_, hfinpart⟩, hinfpart⟩
  by_contra hinf
  obtain ⟨ω, h1, h2⟩ := (h.and (hinfpart hinf 1 one_pos)).exists
  exact h2 (h1 1)
