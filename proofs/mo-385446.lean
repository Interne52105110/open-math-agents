import OMAStatements.S_mo_385446
import Mathlib

/-!
Ville-type maximal inequality. The likelihood process is a nonnegative supermartingale
(pull-out property of the conditional expectation). With c = exp (precision m / 8), the event is
contained in the complement of C N, where C k is the event that the likelihood stays below c at
all times in [m, k]. A first-passage induction on k gives
c * P((C k)ᶜ) + ∫ over C k of L k ≤ ∫ L m ≤ ∫ L 0 = 1.
-/

open MeasureTheory in
open OMA.S_mo_385446 in
theorem OMA.solution : type_of% @OMA.S_mo_385446.main := by
  intro Ω _ μ _ ℱ Y p hp hadp hint hXi hX m N
  -- supermartingale
  have hf : ∀ i, μ[likelihood Y p (i+1) | ℱ i] ≤ᵐ[μ] likelihood Y p i := by
    intro i
    have hmul : likelihood Y p (i+1)
        = likelihood Y p i * (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) := by
      funext ω
      simp only [likelihood, score, precision, Finset.sum_range_succ, Pi.mul_apply]
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 := condExp_mul_of_stronglyMeasurable_left (hadp i)
      (by rw [← hmul]; exact hint (i+1)) (hXi i)
    rw [hmul]
    filter_upwards [h1, hX i] with ω h1 h2
    rw [h1, Pi.mul_apply]
    have h2' : μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ω ≤ 1 := h2
    exact (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le).trans (mul_one _).le
  have hsuper := supermartingale_nat hadp hint hf
  have hL0 : ∫ ω, likelihood Y p 0 ω ∂μ = 1 := by
    simp [likelihood, score, precision]
  have hint1 : ∫ ω, likelihood Y p m ω ∂μ ≤ 1 := by
    have := hsuper.setIntegral_le (Nat.zero_le m) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at this
    linarith
  by_cases hmN : m ≤ N
  swap
  · have hE : {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} = (∅ : Set Ω) :=
      Set.eq_empty_of_forall_notMem (fun ω ⟨n, hn, _⟩ => hmN (le_trans hn.1 hn.2))
    rw [hE, measureReal_empty]
    exact (Real.exp_pos _).le
  obtain ⟨c, hc_def⟩ : ∃ c, c = Real.exp (precision p m / 8) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact Real.exp_pos _
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ → Set Ω,
      ∀ k, C k = ⋂ n ∈ Finset.Icc m k, {ω | likelihood Y p n ω < c} := ⟨_, fun _ => rfl⟩
  have hmem : ∀ k x, x ∈ C k ↔ ∀ n ∈ Finset.Icc m k, likelihood Y p n x < c := by
    intro k x
    rw [hCdef]
    exact Set.mem_iInter₂
  have hC : ∀ k, MeasurableSet[ℱ k] (C k) := by
    intro k
    rw [hCdef]
    exact Finset.measurableSet_biInter _
      (fun n hn => ℱ.mono (Finset.mem_Icc.1 hn).2 _ ((hadp n).measurable measurableSet_Iio))
  have hCa : ∀ k, MeasurableSet (C k) := fun k => ℱ.le k _ (hC k)
  have claim : ∀ k, m ≤ k →
      c * μ.real (C k)ᶜ + ∫ ω in C k, likelihood Y p k ω ∂μ ≤ ∫ ω, likelihood Y p m ω ∂μ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 := integral_add_compl (hCa m) (hint m)
      have h2 : c * μ.real (C m)ᶜ ≤ ∫ ω in (C m)ᶜ, likelihood Y p m ω ∂μ := by
        refine setIntegral_ge_of_const_le_real (hCa m).compl (measure_ne_top _ _)
          (fun x hx => ?_) (hint m).integrableOn
        by_contra h
        rw [not_le] at h
        refine hx ((hmem m x).2 (fun n hn => ?_))
        obtain rfl : n = m := by
          have := Finset.mem_Icc.1 hn
          omega
        exact h
      linarith
    | succ k hk ih =>
      have hsub : C (k+1) ⊆ C k := by
        intro x hx
        rw [hmem] at hx ⊢
        intro n hn
        have := Finset.mem_Icc.1 hn
        exact hx n (Finset.mem_Icc.2 ⟨this.1, by omega⟩)
      have hDm : MeasurableSet (C k \ C (k+1)) := (hCa k).diff (hCa (k+1))
      have hsplit := setIntegral_union (μ := μ) (f := likelihood Y p (k+1))
        (Set.disjoint_left.2 (fun x h1 h2 => h2.2 h1)) hDm
        (hint (k+1)).integrableOn (hint (k+1)).integrableOn
      rw [Set.union_sdiff_cancel hsub] at hsplit
      have hD : c * μ.real (C k \ C (k+1))
          ≤ ∫ ω in C k \ C (k+1), likelihood Y p (k+1) ω ∂μ := by
        refine setIntegral_ge_of_const_le_real hDm (measure_ne_top _ _)
          (fun x hx => ?_) (hint (k+1)).integrableOn
        by_contra h
        rw [not_le] at h
        apply hx.2
        rw [hmem]
        intro n hn
        rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
        rcases Nat.lt_or_ge n (k+1) with h3 | h3
        · exact (hmem k x).1 hx.1 n (Finset.mem_Icc.2 ⟨h1, by omega⟩)
        · obtain rfl : n = k+1 := by omega
          exact h
      have hmeas : μ.real (C (k+1))ᶜ = μ.real (C k)ᶜ + μ.real (C k \ C (k+1)) := by
        have hset : (C (k+1))ᶜ = (C k)ᶜ ∪ (C k \ C (k+1)) := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
          constructor
          · intro h
            by_cases h1 : x ∈ C k
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl h1
          · rintro (h | ⟨_, h⟩)
            · exact fun h' => h (hsub h')
            · exact h
        rw [hset]
        exact measureReal_union (Set.disjoint_left.2 (fun x h1 h2 => h1 h2.1)) hDm
      have hsm : ∫ ω in C k, likelihood Y p (k+1) ω ∂μ ≤ ∫ ω in C k, likelihood Y p k ω ∂μ :=
        hsuper.setIntegral_le (Nat.le_succ k) (hC k)
      rw [hmeas, mul_add]
      linarith
  have hN := claim N hmN
  have hnn : 0 ≤ ∫ ω in C N, likelihood Y p N ω ∂μ :=
    setIntegral_nonneg (hCa N) (fun x _ => (Real.exp_pos _).le)
  have hfinal : c * μ.real (C N)ᶜ ≤ 1 := by linarith
  have hsubE : {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} ⊆ (C N)ᶜ := by
    rintro ω ⟨n, hn, hle⟩ hω
    have h1 := (hmem N ω).1 hω n (Finset.mem_Icc.2 hn)
    have h3 : likelihood Y p n ω = Real.exp (score Y n ω / 2 - precision p n / 8) := rfl
    have hpm : precision p m ≤ precision p n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.1) (fun i _ _ => hp i)
    have h4 : c ≤ likelihood Y p n ω := by
      rw [h3, hc_def]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hE := measureReal_mono (μ := μ) hsubE
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have h5 : c * μ.real (C N)ᶜ * c⁻¹ = μ.real (C N)ᶜ := by
    rw [mul_comm c, mul_assoc, hci, mul_one]
  have h6 := mul_le_mul_of_nonneg_right hfinal (inv_pos.2 hc).le
  rw [Real.exp_neg, ← hc_def]
  linarith
