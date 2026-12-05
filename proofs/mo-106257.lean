import OMAStatements.S_mo_106257
import Mathlib

/-!
Let S k be the event of surviving (not hitting A) up to time k*m. By the hypothesis,
μ (S k) ≤ q ^ k. The hitting time is bounded pointwise by ∑' k, m * 1_{S k}, so its
integral is at most ∑' k, m * q ^ k = m * (1 - q)⁻¹.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_106257.main := by
  intro Ω _ μ _ n X A hmeas _ m q hm _ hstep
  have hSmeas : ∀ k : ℕ, MeasurableSet {ω | ∀ j < k * m, X j ω ∉ A} := by
    intro k
    have he : {ω | ∀ j < k * m, X j ω ∉ A} = ⋂ j, ⋂ (_ : j < k * m), {ω | X j ω ∈ A}ᶜ := by
      ext ω
      simp
    rw [he]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hmeas j).compl
  have hgeo : ∀ k : ℕ, μ {ω | ∀ j < k * m, X j ω ∉ A} ≤ q ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ k ih =>
      calc μ {ω | ∀ j < (k + 1) * m, X j ω ∉ A} ≤ q * μ {ω | ∀ j < k * m, X j ω ∉ A} := hstep k
        _ ≤ q * q ^ k := by gcongr
        _ = q ^ (k + 1) := (pow_succ' q k).symm
  have hpt : ∀ ω, sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} ≤
      ∑' k : ℕ, {ω | ∀ j < k * m, X j ω ∉ A}.indicator (fun _ => (m : ℝ≥0∞)) ω := by
    intro ω
    classical
    by_cases h : ∃ j, X j ω ∈ A
    · have hj0 := Nat.find_spec h
      have hmin : ∀ j < Nat.find h, X j ω ∉ A := fun j hj => Nat.find_min h hj
      have hle : Nat.find h ≤ (Nat.find h / m + 1) * m := by
        rw [Nat.mul_comm]
        exact (Nat.lt_mul_div_succ (Nat.find h) hm).le
      have hmem : ((Nat.find h : ℕ) : ℝ≥0∞) ∈
          {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} := ⟨Nat.find h, rfl, hj0⟩
      calc _ ≤ ((Nat.find h : ℕ) : ℝ≥0∞) := sInf_le hmem
        _ ≤ (((Nat.find h / m + 1) * m : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
        _ = ∑ k ∈ Finset.range (Nat.find h / m + 1),
              {ω | ∀ j < k * m, X j ω ∉ A}.indicator (fun _ => (m : ℝ≥0∞)) ω := by
          rw [Finset.sum_congr rfl (g := fun _ => (m : ℝ≥0∞))]
          · simp
          · intro k hk
            apply Set.indicator_of_mem
            intro j hj
            apply hmin
            have hk' : k ≤ Nat.find h / m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : k * m ≤ Nat.find h := (Nat.le_div_iff_mul_le hm).mp hk'
            omega
        _ ≤ _ := ENNReal.sum_le_tsum _
    · have h' : ∀ j, X j ω ∉ A := fun j hj => h ⟨j, hj⟩
      have hall : ∀ k : ℕ, {ω | ∀ j < k * m, X j ω ∉ A}.indicator (fun _ => (m : ℝ≥0∞)) ω
          = (m : ℝ≥0∞) := by
        intro k
        apply Set.indicator_of_mem
        intro j _
        exact h' j
      rw [tsum_congr hall, ENNReal.tsum_const_eq_top_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne')]
      exact le_top
  calc _ ≤ ∫⁻ ω, ∑' k : ℕ, {ω | ∀ j < k * m, X j ω ∉ A}.indicator (fun _ => (m : ℝ≥0∞)) ω ∂μ :=
        lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ ω, {ω | ∀ j < k * m, X j ω ∉ A}.indicator (fun _ => (m : ℝ≥0∞)) ω ∂μ :=
        lintegral_tsum (fun k => (measurable_const.indicator (hSmeas k)).aemeasurable)
    _ = ∑' k : ℕ, (m : ℝ≥0∞) * μ {ω | ∀ j < k * m, X j ω ∉ A} :=
        tsum_congr (fun k => lintegral_indicator_const (hSmeas k) _)
    _ ≤ ∑' k : ℕ, (m : ℝ≥0∞) * q ^ k := ENNReal.tsum_le_tsum (fun k => by gcongr; exact hgeo k)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
