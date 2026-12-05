import OMAStatements.S_oeis_a081053
import Mathlib

/-!
If `k = p ^ 2 + q` with `k` at most `108`, then `p < 11` and `q = k - p ^ 2`. So for these `k` the
property is equivalent to a bounded search over `p < 11` asking that `p` and `k - p ^ 2` be prime,
and the bounded statement is decided by evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := by
  have key : ∀ k ∈ Finset.Icc 1 108,
      ((∃ p ∈ Finset.range 11, p.Prime ∧ p ^ 2 ≤ k ∧ (k - p ^ 2).Prime) ↔
        k ∈ OMA.S_oeis_a081053.terms) := by
    decide +kernel
  intro k hk
  rw [← key k hk]
  constructor
  · rintro ⟨p, q, hp, hq, e⟩
    have hk2 := (Finset.mem_Icc.mp hk).2
    have hp3 : p < 11 := by
      by_contra hcon
      have h11 : 11 ≤ p := by omega
      have h121 := Nat.pow_le_pow_left h11 2
      omega
    refine ⟨p, Finset.mem_range.mpr hp3, hp, by omega, ?_⟩
    have hq2 : k - p ^ 2 = q := by omega
    rw [hq2]
    exact hq
  · rintro ⟨p, -, hp, hle, hq⟩
    exact ⟨p, k - p ^ 2, hp, hq, by omega⟩
