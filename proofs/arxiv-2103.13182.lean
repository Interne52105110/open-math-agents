import OMAStatements.S_arxiv_2103_13182
import Mathlib

/-!
The two factors `d + k` and `d - k + 1` have odd sum, so their product is even. The difference of
two values of the bound is `(b - a) (a + b - 1) / 2`, and after clearing the denominator the last
inequality reduces to `0 ≤ (d + k - 2) (k - 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182.main := by
  intro d hd
  have hdq : (4 : ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hev : Even ((d + k) * (d - k + 1)) := by
      rcases Int.even_or_odd (d + k) with h | h
      · exact h.mul_right _
      · obtain ⟨m, hm⟩ := h
        exact Even.mul_left ⟨m - k + 1, by omega⟩ _
    obtain ⟨z, hz⟩ := hev
    refine ⟨z, ?_⟩
    have hq : ((d : ℚ) + k) * ((d : ℚ) - k + 1) = (z : ℚ) + z := by exact_mod_cast hz
    unfold OMA.S_arxiv_2103_13182.bound
    rw [hq]
    ring
  · intro a ha b _ hab
    have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast ha.1
    have hab' : (a : ℚ) < b := by exact_mod_cast hab
    have key : ((d : ℚ) + b) * ((d : ℚ) - b + 1) < ((d : ℚ) + a) * ((d : ℚ) - a + 1) := by
      nlinarith [mul_pos (sub_pos.2 hab') (show (0 : ℚ) < a + b - 1 by linarith)]
    unfold OMA.S_arxiv_2103_13182.bound
    linarith
  · intro k hk2 _
    have hk2q : (2 : ℚ) ≤ k := by exact_mod_cast hk2
    have hpos : (0 : ℚ) < (d : ℚ) + k - 2 := by linarith
    unfold OMA.S_arxiv_2103_13182.bound
    push_cast
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hpos.le (show (0 : ℚ) ≤ (k : ℚ) - 1 by linarith)]
