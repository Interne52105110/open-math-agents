import OMAStatements.S_oeis_a228803
import Mathlib

/-!
The statement is false as written. The number `1` is a denominator (of the continued fraction
`[1]`), so the first claim would give an index `n` with `a n = 1`. Under the two claims the set of
denominators is infinite, so `Nat.nth` is strictly increasing on it; since `a n` is the entry of
index `n + 1`, the entry of index `0` would be smaller than `1`, hence equal to `0`. But every
entry is a denominator of a rational number, and such a denominator is never `0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228803.main) := by
  rintro ⟨hr, hm⟩
  have h1 : OMA.S_oeis_a228803.IsDenominator 1 :=
    ⟨[1], by simp, by simp, by simp [OMA.S_oeis_a228803.continuedFraction]⟩
  have hinf : {d : ℕ | OMA.S_oeis_a228803.IsDenominator d}.Infinite := by
    have h := Set.infinite_range_of_injective hm.injective
    rw [hr] at h
    exact h
  obtain ⟨n, hn⟩ : (1 : ℕ) ∈ Set.range OMA.S_oeis_a228803.a := by
    rw [hr]
    exact h1
  have hlt : Nat.nth OMA.S_oeis_a228803.IsDenominator 0 <
      Nat.nth OMA.S_oeis_a228803.IsDenominator (n + 1) :=
    Nat.nth_strictMono hinf (Nat.succ_pos n)
  have ha : OMA.S_oeis_a228803.a n = Nat.nth OMA.S_oeis_a228803.IsDenominator (n + 1) := rfl
  have h0 : Nat.nth OMA.S_oeis_a228803.IsDenominator 0 = 0 := by omega
  have hmem := Nat.nth_mem_of_infinite hinf 0
  rw [h0] at hmem
  obtain ⟨l, -, -, hden⟩ := hmem
  exact (Rat.den_pos _).ne' hden
