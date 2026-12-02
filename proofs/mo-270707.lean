import OMAStatements.S_mo_270707
import Mathlib

/-!
Part 1: Chebyshev around the true mean n*(D-1)/2 of the sum, which is at distance n/2 from n*D/2;
pairwise independence gives variance at most n*D^2. Part 2: on Fin 2 with the uniform measure,
take every X i equal to the identity; the event is the singleton {1}, of mass 1/2.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ n D hn hD X ε hε hlaw hind
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    by_cases hcase : (n : ℝ) / 4 ≤ ε
    · calc P _ ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ hnpos]
          nlinarith [sq_nonneg (D : ℝ)]
    replace hcase := not_le.mp hcase
    set Y : Fin n → Ω → ℝ := fun i ω => ((X i ω).val : ℝ) with hYdef
    have hf : Measurable (fun k : Fin D => ((k : ℕ) : ℝ)) := measurable_of_finite _
    have hYm : ∀ i, AEStronglyMeasurable (Y i) P := fun i =>
      (hf.comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable
    have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => Nat.cast_nonneg _
    have hYD : ∀ i ω, Y i ω ≤ D := fun i ω => by
      simp only [hYdef]
      exact_mod_cast (X i ω).isLt.le
    have hYL : ∀ i, MemLp (Y i) 2 P := fun i =>
      MemLp.of_bound (hYm i) D (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY0 i ω)]
        exact hYD i ω)
    have hsum : (∑ k : Fin D, ((k : ℕ) : ℝ)) * 2 = D * (D - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) D]
      have h1 : ((∑ i ∈ Finset.range D, i : ℕ) : ℝ) * 2 = (D : ℝ) * ((D - 1 : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_range_id_mul_two D
      rw [Nat.cast_sum, Nat.cast_sub hD, Nat.cast_one] at h1
      exact h1
    have hmean : ∀ i, P[Y i] = ((D : ℝ) - 1) / 2 := by
      intro i
      have h := (hlaw i).integral_comp hf.aestronglyMeasurable
      rw [show Y i = (fun k : Fin D => ((k : ℕ) : ℝ)) ∘ X i from rfl, h,
        integral_fintype Integrable.of_finite]
      have hs : ∀ k : Fin D, (uniformOn (Set.univ : Set (Fin D))).real {k} = (D : ℝ)⁻¹ := by
        intro k
        simp [Measure.real, uniformOn_univ]
      simp only [hs, smul_eq_mul, ← Finset.mul_sum]
      field_simp
      linarith
    have hS : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by
      ext ω
      simp [Finset.sum_apply]
    have hES : P[∑ i, Y i] = n * (((D : ℝ) - 1) / 2) := by
      rw [← hS, integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
      simp [hmean]
    have hvar1 : ∀ i, variance (Y i) P ≤ (D : ℝ) ^ 2 := by
      intro i
      refine (variance_le_expectation_sq (hYm i)).trans ?_
      have hle : ∀ ω, (Y i ^ 2) ω ≤ (fun _ => (D : ℝ) ^ 2) ω := fun ω => by
        simp only [Pi.pow_apply]
        exact pow_le_pow_left₀ (hY0 i ω) (hYD i ω) 2
      have h2 := integral_mono (μ := P) (hYL i).integrable_sq (integrable_const ((D : ℝ) ^ 2)) hle
      simpa using h2
    have hvar : variance (∑ i, Y i) P ≤ n * (D : ℝ) ^ 2 := by
      rw [IndepFun.variance_sum (fun i _ => hYL i)
        (fun i _ j _ hij => (hind i j hij).comp hf hf)]
      calc ∑ i, variance (Y i) P ≤ ∑ _i : Fin n, (D : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hvar1 i
        _ = n * (D : ℝ) ^ 2 := by simp
    set c : ℝ := n / 2 - ε with hc
    have hcpos : 0 < c := by linarith
    have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ (fun i _ => hYL i)) hcpos
    have hsub : {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
        {ω | c ≤ |(∑ i, Y i) ω - P[∑ i, Y i]|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hES, Finset.sum_apply]
      have := (abs_le.mp hω).1
      exact le_abs.mpr (Or.inl (by simp only [hYdef]; linarith))
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hc2 : (n : ℝ) ^ 2 / 16 ≤ c ^ 2 := by nlinarith
    have hv0 : 0 ≤ variance (∑ i, Y i) P := variance_nonneg _ _
    rw [div_le_div_iff₀ (by positivity) hnpos]
    calc variance (∑ i, Y i) P * n ≤ n * (D : ℝ) ^ 2 * n :=
          mul_le_mul_of_nonneg_right hvar hnpos.le
      _ = 16 * (D : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 16) := by ring
      _ ≤ 16 * (ε + (D : ℝ) ^ 2) * c ^ 2 := by
          apply mul_le_mul (by linarith) hc2 (by positivity) (by positivity)
  · intro n hn P
    refine ⟨fun _ => id, fun _ => ⟨measurable_id.aemeasurable, Measure.map_id⟩, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hset : {ω : Fin 2 | (∑ _i : Fin n, ((id ω : Fin 2).val : ℝ)) = (n : ℝ) * 2 / 2} =
        {1} := by
      ext ω
      fin_cases ω <;> simp [hn']
    rw [hset]
    simp [P, uniformOn_univ]
