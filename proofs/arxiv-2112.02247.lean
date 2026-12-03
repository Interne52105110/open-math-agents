import OMAStatements.S_arxiv_2112_02247
import Mathlib

/-!
Let `x < y` and `t ∈ [a, b]`, and suppose `γ y t < γ x t`. The difference `s ↦ γ y s - γ x s` is
continuous on `[t, b]`, negative at `t` and equal to `y - x > 0` at `b`, so it vanishes at some `c`
with `t < c < b`. Then `c ∈ (a, b)` and `γ y c = γ x c`, against the hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247.main := by
  intro a b γ _ hcont hend hne t ht x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_refl _
  by_contra hcon
  have hcon' : γ y t < γ x t := not_le.mp hcon
  have hc : ContinuousOn (fun s => γ y s - γ x s) (Set.Icc t b) :=
    ((hcont y).sub (hcont x)).mono (Set.Icc_subset_Icc_left ht.1)
  have hb : γ y b - γ x b = y - x := by rw [hend, hend]
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun s => γ y s - γ x s) t) ((fun s => γ y s - γ x s) b) := by
    constructor
    · show γ y t - γ x t ≤ 0
      linarith
    · show 0 ≤ γ y b - γ x b
      linarith
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc ht.2 hc h0
  have hc3 : γ y c - γ x c = 0 := hc2
  have hc0 : γ y c = γ x c := by linarith
  have hct : t < c := by
    rcases eq_or_lt_of_le hc1.1 with h | h
    · rw [← h] at hc0
      linarith
    · exact h
  have hcb : c < b := by
    rcases eq_or_lt_of_le hc1.2 with h | h
    · rw [h] at hc3
      linarith
    · exact h
  exact hne y x hlt.ne' c ⟨lt_of_le_of_lt ht.1 hct, hcb⟩ hc0
