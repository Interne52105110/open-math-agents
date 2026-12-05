import OMAStatements.S_mo_287931
import Mathlib

/-!
Arc part: if the arc starting at `s` holds some points, pick for each such point a representative
`a j + 2πk_j` in `[s, s + w]` and let `j0` minimise it; every representative then lies in
`[t_j0, t_j0 + w]`, so the arc at `s` is contained in the arc starting at `a j0`. Hence an index
maximising the count over the observed starts is optimal for every start.
Cosine part: the score at `b` equals `R.re cos b + R.im sin b = ‖R‖ cos (arg R - b) ≤ ‖R‖`, which
is the score at `arg R`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_287931.main := by
  intro n hn a w hw _
  have hmem : ∀ s j, j ∈ OMA.S_mo_287931.inliers a w s ↔
      ∃ k : ℤ, s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
    intro s j
    simp [OMA.S_mo_287931.inliers]
  have hcos : ∀ (T : Finset (Fin n)) (b : ℝ), ∑ j ∈ T, Real.cos (a j - b) ≤
      ∑ j ∈ T, Real.cos (a j - (OMA.S_mo_287931.resultant a T).arg) := by
    intro T b
    have hf : ∀ c, ∑ j ∈ T, Real.cos (a j - c) = (OMA.S_mo_287931.resultant a T).re * Real.cos c
        + (OMA.S_mo_287931.resultant a T).im * Real.sin c := by
      intro c
      simp only [Real.cos_sub]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rfl
    rw [hf, hf, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
    have h1 : Real.cos (OMA.S_mo_287931.resultant a T).arg * Real.cos b
        + Real.sin (OMA.S_mo_287931.resultant a T).arg * Real.sin b ≤ 1 := by
      rw [← Real.cos_sub]
      exact Real.cos_le_one _
    have e : ‖OMA.S_mo_287931.resultant a T‖ * Real.cos (OMA.S_mo_287931.resultant a T).arg
        * Real.cos (OMA.S_mo_287931.resultant a T).arg
        + ‖OMA.S_mo_287931.resultant a T‖ * Real.sin (OMA.S_mo_287931.resultant a T).arg
        * Real.sin (OMA.S_mo_287931.resultant a T).arg = ‖OMA.S_mo_287931.resultant a T‖ := by
      have := Real.sin_sq_add_cos_sq (OMA.S_mo_287931.resultant a T).arg
      linear_combination ‖OMA.S_mo_287931.resultant a T‖ * this
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (OMA.S_mo_287931.resultant a T)), e]
  have hcover : ∀ s, (OMA.S_mo_287931.inliers a w s).Nonempty →
      ∃ i, OMA.S_mo_287931.inliers a w s ⊆ OMA.S_mo_287931.inliers a w (a i) := by
    intro s hne
    have hk : ∀ j ∈ OMA.S_mo_287931.inliers a w s,
        ∃ k : ℤ, s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w :=
      fun j hj => (hmem s j).1 hj
    choose! k hk using hk
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _
      (fun j => a j + (k j : ℝ) * (2 * Real.pi)) hne
    refine ⟨j0, fun j hj => (hmem _ _).2 ⟨k j - k j0, ?_, ?_⟩⟩
    · have := hmin j hj
      push_cast
      linarith
    · have h1 := (hk j hj).2
      have h2 := (hk j0 hj0).1
      push_cast
      linarith
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (OMA.S_mo_287931.inliers a w (a i)).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i0, ?_⟩
  intro S
  refine ⟨⟨i0, (hmem _ _).2 ⟨0, by simp, by simpa using hw⟩⟩, ?_, hcos S⟩
  intro s
  rcases (OMA.S_mo_287931.inliers a w s).eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := hcover s h
    exact (Finset.card_le_card hi).trans (hmax i (Finset.mem_univ _))
