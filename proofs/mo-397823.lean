import OMAStatements.S_mo_397823
import Mathlib

/-!
With `a i = coordinate N i - x`, the function `g t = ∑ a i exp (e i + t a i)` is continuous,
positive for large `t` (the top coordinate gives `a = 1 - x > 0`) and negative for very negative
`t` (the bottom coordinate gives `a = -1 - x < 0`), so it vanishes at some `t` by the
intermediate value theorem. The Gibbs weights `p` then satisfy the constraints, and
`objective e p = log Z` while for any feasible `q`, termwise `log y ≤ y - 1` gives
`objective e q ≤ log Z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx1 hx2
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hlt : 2 * N < 2 * N + 1 := by omega
  have hlt0 : 0 < 2 * N + 1 := by omega
  have htop : OMA.S_mo_397823.coordinate N ⟨2 * N, hlt⟩ = 1 := by
    show (((2 * N : ℕ) : ℝ) - N) / N = 1
    rw [div_eq_one_iff_eq hNr]
    push_cast
    ring
  have hbot : OMA.S_mo_397823.coordinate N ⟨0, hlt0⟩ = -1 := by
    show (((0 : ℕ) : ℝ) - N) / N = -1
    rw [Nat.cast_zero, zero_sub, neg_div, div_self hNr]
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * N + 1) → ℝ,
      ∀ i, OMA.S_mo_397823.coordinate N i - x = a i :=
    ⟨fun i => OMA.S_mo_397823.coordinate N i - x, fun _ => rfl⟩
  have hc : ∀ i, OMA.S_mo_397823.coordinate N i = a i + x := by
    intro i
    rw [← ha]
    ring
  have hatop : a ⟨2 * N, hlt⟩ = 1 - x := by rw [← ha, htop]
  have habot : a ⟨0, hlt0⟩ = -(1 + x) := by
    rw [← ha, hbot]
    ring
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ i, |a i| * Real.exp (e i) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hlow : ∀ t : ℝ, 0 ≤ t → ∀ k, a k * Real.exp (e k + t * a k) ≤
      (∑ i, a i * Real.exp (e i + t * a i)) + C := by
    intro t ht k
    have hterm : ∀ i, 0 ≤ a i * Real.exp (e i + t * a i) + |a i| * Real.exp (e i) := by
      intro i
      rcases le_or_gt 0 (a i) with h | h
      · linarith [mul_nonneg h (Real.exp_pos (e i + t * a i)).le,
          mul_nonneg (abs_nonneg (a i)) (Real.exp_pos (e i)).le]
      · have hE : Real.exp (e i + t * a i) ≤ Real.exp (e i) :=
          Real.exp_le_exp.2 (by nlinarith)
        rw [abs_of_neg h]
        nlinarith [mul_nonneg (neg_nonneg.2 h.le) (sub_nonneg.2 hE)]
    have hs : a k * Real.exp (e k + t * a k) + |a k| * Real.exp (e k) ≤
        ∑ i, (a i * Real.exp (e i + t * a i) + |a i| * Real.exp (e i)) :=
      Finset.single_le_sum (f := fun i => a i * Real.exp (e i + t * a i) + |a i| * Real.exp (e i))
        (fun i _ => hterm i) (Finset.mem_univ k)
    rw [Finset.sum_add_distrib, ← hC] at hs
    linarith [mul_nonneg (abs_nonneg (a k)) (Real.exp_pos (e k)).le]
  have hup : ∀ t : ℝ, t ≤ 0 → ∀ k, (∑ i, a i * Real.exp (e i + t * a i)) - C ≤
      a k * Real.exp (e k + t * a k) := by
    intro t ht k
    have hterm : ∀ i, 0 ≤ |a i| * Real.exp (e i) - a i * Real.exp (e i + t * a i) := by
      intro i
      rcases le_or_gt (a i) 0 with h | h
      · linarith [mul_nonneg (neg_nonneg.2 h) (Real.exp_pos (e i + t * a i)).le,
          mul_nonneg (abs_nonneg (a i)) (Real.exp_pos (e i)).le]
      · have hE : Real.exp (e i + t * a i) ≤ Real.exp (e i) :=
          Real.exp_le_exp.2 (by nlinarith)
        rw [abs_of_pos h]
        nlinarith [mul_nonneg h.le (sub_nonneg.2 hE)]
    have hs : |a k| * Real.exp (e k) - a k * Real.exp (e k + t * a k) ≤
        ∑ i, (|a i| * Real.exp (e i) - a i * Real.exp (e i + t * a i)) :=
      Finset.single_le_sum (f := fun i => |a i| * Real.exp (e i) - a i * Real.exp (e i + t * a i))
        (fun i _ => hterm i) (Finset.mem_univ k)
    rw [Finset.sum_sub_distrib, ← hC] at hs
    linarith [mul_nonneg (abs_nonneg (a k)) (Real.exp_pos (e k)).le]
  have hbig : ∀ E D : ℝ, 0 < D → C < D * Real.exp (E + (|E| + C / D) / D * D) := by
    intro E D hD
    rw [div_mul_cancel₀ _ hD.ne']
    have h1 := Real.add_one_le_exp (E + (|E| + C / D))
    have h2 := neg_abs_le E
    have h3 : C / D + 1 ≤ Real.exp (E + (|E| + C / D)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [mul_add, mul_comm D (C / D), div_mul_cancel₀ C hD.ne'] at h4
    linarith
  have hd1 : 0 < 1 - x := by linarith
  have hd2 : 0 < 1 + x := by linarith
  have hTnn : 0 ≤ (|e ⟨2 * N, hlt⟩| + C / (1 - x)) / (1 - x) :=
    div_nonneg (add_nonneg (abs_nonneg _) (div_nonneg hC0 hd1.le)) hd1.le
  have hT'nn : 0 ≤ (|e ⟨0, hlt0⟩| + C / (1 + x)) / (1 + x) :=
    div_nonneg (add_nonneg (abs_nonneg _) (div_nonneg hC0 hd2.le)) hd2.le
  have hpos := hlow _ hTnn ⟨2 * N, hlt⟩
  rw [hatop] at hpos
  have hpos' := hbig (e ⟨2 * N, hlt⟩) (1 - x) hd1
  have hneg := hup _ (neg_nonpos.2 hT'nn) ⟨0, hlt0⟩
  rw [habot, neg_mul_neg] at hneg
  have hneg' := hbig (e ⟨0, hlt0⟩) (1 + x) hd2
  have hcont : Continuous (fun t : ℝ => ∑ i, a i * Real.exp (e i + t * a i)) := by fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show -((|e ⟨0, hlt0⟩| + C / (1 + x)) / (1 + x)) ≤ (|e ⟨2 * N, hlt⟩| + C / (1 - x)) / (1 - x)
      by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  have ht' : ∑ i, a i * Real.exp (e i + t * a i) = 0 := ht
  refine ⟨t, ?_⟩
  intro w p
  have hw : ∀ i, w i = Real.exp (e i + t * a i) := by
    intro i
    show Real.exp (e i + t * (OMA.S_mo_397823.coordinate N i - x)) = _
    rw [ha]
  have hZ : 0 < ∑ j, w j :=
    Finset.sum_pos (fun j _ => by rw [hw]; exact Real.exp_pos _) Finset.univ_nonempty
  have hp : ∀ i, p i = w i / ∑ j, w j := fun i => rfl
  have hsum0 : ∑ i, a i * w i = 0 := by
    simp only [hw]
    exact ht'
  have hpos : ∀ i, 0 < p i := by
    intro i
    rw [hp]
    exact div_pos (by rw [hw]; exact Real.exp_pos _) hZ
  have hp1 : ∑ i, p i = 1 := by
    simp only [hp]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hap : ∑ i, a i * p i = 0 := by
    simp only [hp, ← mul_div_assoc]
    rw [← Finset.sum_div, hsum0, zero_div]
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (∑ j, w j) := ⟨_, rfl⟩
  have hlogp : ∀ i, Real.log (p i) = e i + t * a i - L := by
    intro i
    rw [hp, Real.log_div (by rw [hw]; exact (Real.exp_pos _).ne') hZ.ne', hw, Real.log_exp, ← hL]
  have hobjp : OMA.S_mo_397823.objective e p = L := by
    show ∑ i, (e i - Real.log (p i)) * p i = L
    have : ∀ i, (e i - Real.log (p i)) * p i = L * p i - t * (a i * p i) := by
      intro i
      rw [hlogp]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hap]
    ring
  refine ⟨?_, hpos, hp1, ?_, ?_⟩
  · simp only [ha]
    exact hsum0
  · simp only [hc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hap]
    ring
  · intro q hq0 hq1 hqx
    have haq : ∑ i, a i * q i = 0 := by
      simp only [hc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq1] at hqx
      linarith
    have hterm : ∀ i, (e i - Real.log (q i)) * q i ≤ (L - t * a i) * q i + (p i - q i) := by
      intro i
      rcases (hq0 i).eq_or_lt with h | h
      · rw [← h]
        simp only [mul_zero, zero_add, sub_zero]
        exact (hpos i).le
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos i) h)
        rw [Real.log_div (hpos i).ne' h.ne', hlogp] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h.le
        have h3 : q i * (p i / q i) = p i := by rw [mul_comm, div_mul_cancel₀ _ h.ne']
        nlinarith [h2, h3]
    have hs : ∑ i, (e i - Real.log (q i)) * q i ≤ ∑ i, ((L - t * a i) * q i + (p i - q i)) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hR : ∑ i, ((L - t * a i) * q i + (p i - q i)) = L := by
      have : ∀ i, (L - t * a i) * q i + (p i - q i) = L * q i - t * (a i * q i) + p i - q i := by
        intro i
        ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hp1,
        haq]
      ring
    rw [hobjp]
    rw [hR] at hs
    exact hs
