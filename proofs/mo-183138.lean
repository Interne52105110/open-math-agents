import OMAStatements.S_mo_183138
import Mathlib

/-!
Since s is antitone, (n+1) * s n is at most the sum of the first n+1 terms, which is at most the
full sum of the nonnegative series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs h0 hanti n
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum _ (fun i _ => h0 i)
  have h2 : (Finset.range (n + 1)).card • s n ≤ ∑ k ∈ Finset.range (n + 1), s k :=
    Finset.card_nsmul_le_sum _ _ _ (fun k hk => hanti (by
      have := Finset.mem_range.1 hk
      omega))
  rw [Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith
