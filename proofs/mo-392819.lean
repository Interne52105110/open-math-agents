import OMAStatements.S_mo_392819
import Mathlib

/-!
With `D = S - St` and `B = Ah`, the quantity in the hypothesis equals
`D + B D B* + ((A - B) S A* + B S (A* - B*))`. Hence
`‖D‖ ≤ ‖Q‖ + ‖B‖^2 ‖D‖ + ‖B - A‖ ‖S‖ (‖A‖ + ‖B‖)`, and when `‖B - A‖` is small, `‖B‖` stays
below a constant `c < 1`, so `(1 - c^2) ‖D‖` is small as soon as `‖Q‖` and `‖B - A‖` are small.
The event `ε ≤ ‖D‖` is therefore contained in the union of two events whose probabilities tend
to zero.
-/

private lemma mo_392819_key {R : Type*} [NormedRing R] (A B S P A' B' : R) (c δ ε : ℝ)
    (hA' : ‖A'‖ = ‖A‖) (hB' : ‖B'‖ = ‖B‖) (hAB' : ‖A' - B'‖ = ‖B - A‖)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hac : ‖A‖ + δ ≤ c) (hδ0 : 0 ≤ δ)
    (hδ2 : δ * (4 * (‖S‖ + 1)) ≤ (1 - c * c) * ε)
    (ht : ‖B - A‖ < δ) (hq : ‖S - P + A * S * A' - B * P * B'‖ < (1 - c * c) * ε / 2) :
    ‖S - P‖ < ε := by
  have hK : 0 < 1 - c * c := by
    nlinarith [mul_pos (sub_pos.mpr hc1) (show (0 : ℝ) < 1 + c by linarith)]
  have hx0 : 0 ≤ ‖S - P‖ := norm_nonneg _
  have hβ0 : 0 ≤ ‖B‖ := norm_nonneg _
  have ht0 : 0 ≤ ‖B - A‖ := norm_nonneg _
  have hs0 : 0 ≤ ‖S‖ := norm_nonneg _
  have ha0 : 0 ≤ ‖A‖ := norm_nonneg _
  have ha1 : ‖A‖ ≤ 1 := by linarith
  have hβ : ‖B‖ ≤ c := by
    have h : ‖B‖ ≤ ‖A‖ + ‖B - A‖ := by
      calc ‖B‖ = ‖A + (B - A)‖ := by rw [add_sub_cancel]
        _ ≤ ‖A‖ + ‖B - A‖ := norm_add_le _ _
    linarith
  have hid : S - P = (S - P + A * S * A' - B * P * B') - B * (S - P) * B' -
      ((A - B) * S * A' + B * S * (A' - B')) := by
    simp only [mul_sub, sub_mul]
    abel
  have hBDB : ‖B * (S - P) * B'‖ ≤ ‖B‖ * ‖S - P‖ * ‖B‖ := by
    calc ‖B * (S - P) * B'‖ ≤ ‖B * (S - P)‖ * ‖B'‖ := norm_mul_le _ _
      _ ≤ ‖B‖ * ‖S - P‖ * ‖B'‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B‖ * ‖S - P‖ * ‖B‖ := by rw [hB']
  have hX : ‖(A - B) * S * A'‖ ≤ ‖B - A‖ * ‖S‖ * ‖A‖ := by
    calc ‖(A - B) * S * A'‖ ≤ ‖(A - B) * S‖ * ‖A'‖ := norm_mul_le _ _
      _ ≤ ‖A - B‖ * ‖S‖ * ‖A'‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B - A‖ * ‖S‖ * ‖A‖ := by rw [hA', norm_sub_rev]
  have hY : ‖B * S * (A' - B')‖ ≤ ‖B‖ * ‖S‖ * ‖B - A‖ := by
    calc ‖B * S * (A' - B')‖ ≤ ‖B * S‖ * ‖A' - B'‖ := norm_mul_le _ _
      _ ≤ ‖B‖ * ‖S‖ * ‖A' - B'‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B‖ * ‖S‖ * ‖B - A‖ := by rw [hAB']
  have h1 : ‖S - P‖ ≤ ‖S - P + A * S * A' - B * P * B'‖ + ‖B‖ * ‖S - P‖ * ‖B‖ +
      (‖B - A‖ * ‖S‖ * ‖A‖ + ‖B‖ * ‖S‖ * ‖B - A‖) := by
    calc ‖S - P‖ = ‖(S - P + A * S * A' - B * P * B') - B * (S - P) * B' -
          ((A - B) * S * A' + B * S * (A' - B'))‖ := congrArg norm hid
      _ ≤ ‖(S - P + A * S * A' - B * P * B') - B * (S - P) * B'‖ +
          ‖(A - B) * S * A' + B * S * (A' - B')‖ := norm_sub_le _ _
      _ ≤ (‖S - P + A * S * A' - B * P * B'‖ + ‖B * (S - P) * B'‖) +
          (‖(A - B) * S * A'‖ + ‖B * S * (A' - B')‖) :=
        add_le_add (norm_sub_le _ _) (norm_add_le _ _)
      _ ≤ ‖S - P + A * S * A' - B * P * B'‖ + ‖B‖ * ‖S - P‖ * ‖B‖ +
          (‖B - A‖ * ‖S‖ * ‖A‖ + ‖B‖ * ‖S‖ * ‖B - A‖) :=
        add_le_add (add_le_add le_rfl hBDB) (add_le_add hX hY)
  have e1 : ‖B‖ * ‖S - P‖ * ‖B‖ ≤ c * ‖S - P‖ * c := by
    calc ‖B‖ * ‖S - P‖ * ‖B‖ ≤ c * ‖S - P‖ * ‖B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hx0) hβ0
      _ ≤ c * ‖S - P‖ * c := mul_le_mul_of_nonneg_left hβ (mul_nonneg hc0 hx0)
  have e2 : ‖B - A‖ * ‖S‖ * ‖A‖ ≤ δ * ‖S‖ := by
    calc ‖B - A‖ * ‖S‖ * ‖A‖ ≤ δ * ‖S‖ * ‖A‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le hs0) ha0
      _ ≤ δ * ‖S‖ * 1 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hδ0 hs0)
      _ = δ * ‖S‖ := mul_one _
  have e3 : ‖B‖ * ‖S‖ * ‖B - A‖ ≤ δ * ‖S‖ := by
    calc ‖B‖ * ‖S‖ * ‖B - A‖ ≤ 1 * ‖S‖ * ‖B - A‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hβ.trans hc1.le) hs0) ht0
      _ ≤ 1 * ‖S‖ * δ := mul_le_mul_of_nonneg_left ht.le (mul_nonneg zero_le_one hs0)
      _ = δ * ‖S‖ := by ring
  have e4 : (1 - c * c) * ‖S - P‖ < (1 - c * c) * ε := by
    nlinarith [e1, e2, e3, h1, hq, hδ2, hδ0]
  exact lt_of_mul_lt_mul_left e4 hK.le

open Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_392819.main := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA1 hAh hQ ε hε
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + ‖A‖) / 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hc0 : 0 ≤ c := by
    rw [hc]
    linarith
  have hc1 : c < 1 := by
    rw [hc]
    linarith
  have hK : 0 < 1 - c * c := by
    nlinarith [mul_pos (sub_pos.mpr hc1) (show (0 : ℝ) < 1 + c by linarith)]
  have hpos : (0 : ℝ) < 4 * (‖S‖ + 1) := by linarith [norm_nonneg S]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
      δ = min ((1 - ‖A‖) / 2) ((1 - c * c) * ε / (4 * (‖S‖ + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith) (div_pos (mul_pos hK hε) hpos)
  have hδ1 : ‖A‖ + δ ≤ c := by
    have h : δ ≤ (1 - ‖A‖) / 2 := by
      rw [hδ]
      exact min_le_left _ _
    rw [hc]
    linarith
  have hδ2 : δ * (4 * (‖S‖ + 1)) ≤ (1 - c * c) * ε := by
    rw [hδ]
    exact (le_div_iff₀ hpos).mp (min_le_right _ _)
  have hη0 : 0 < (1 - c * c) * ε / 2 := div_pos (mul_pos hK hε) two_pos
  have hsub : ∀ T : ℕ, {ω | ε ≤ ‖S - St T ω‖} ⊆
      {ω | δ ≤ ‖Ah T ω - A‖} ∪ {ω | (1 - c * c) * ε / 2 ≤
        ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    obtain ⟨ht, hq⟩ := hcon
    have hlt := mo_392819_key A (Ah T ω) S (St T ω) (ContinuousLinearMap.adjoint A)
      (ContinuousLinearMap.adjoint (Ah T ω)) c δ ε
      (LinearIsometryEquiv.norm_map _ A) (LinearIsometryEquiv.norm_map _ (Ah T ω))
      (by rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev])
      hc0 hc1 hδ1 hδ0.le hδ2 ht hq
    exact absurd hω (not_le.mpr hlt)
  have hle : ∀ T : ℕ, μ {ω | ε ≤ ‖S - St T ω‖} ≤
      μ {ω | δ ≤ ‖Ah T ω - A‖} + μ {ω | (1 - c * c) * ε / 2 ≤
        ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} :=
    fun T => (measure_mono (hsub T)).trans (measure_union_le _ _)
  have hlim := (hAh δ hδ0).add (hQ _ hη0)
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hle
