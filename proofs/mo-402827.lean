import OMAStatements.S_mo_402827
import Mathlib

/-!
Every element of `search s B` exceeds `s` and is a value: either it is `cap s = 2 ^ (log 2 s + 1)`,
the value of the exponent vector supported at the prime 2, or a filtered candidate.
For any exponent vector `a` with `s < value a`, either `cap s ≤ value a`, or each prime power
`p ^ a p` divides `value a < cap s`, so `a p ≤ log p (cap s)` and `value a` is a candidate.
The counts come from `Fintype.card_pi` and `Finset.card_image_le`.
-/

open OMA.S_mo_402827 in
theorem OMA.solution : type_of% @OMA.S_mo_402827.main := by
  intro s B hB
  have hcap : s < cap s := Nat.lt_pow_succ_log_self one_lt_two s
  have h2mem : (2 : ℕ) ∈ primes B :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hcapval : ∃ a : P B → ℕ, value a = cap s := by
    refine ⟨fun p => if (p : ℕ) = 2 then Nat.log 2 s + 1 else 0, ?_⟩
    unfold value
    rw [Fintype.prod_eq_single (⟨2, h2mem⟩ : P B) ?_]
    · show (2 : ℕ) ^ (if (2 : ℕ) = 2 then Nat.log 2 s + 1 else 0) = cap s
      rw [if_pos rfl]
      rfl
    · intro p hp
      have hp2 : (p : ℕ) ≠ 2 := fun h => hp (Subtype.ext h)
      simp only [if_neg hp2, pow_zero]
  have hmem : next s B ∈ search s B := Finset.min'_mem _ _
  have hle : ∀ m ∈ search s B, next s B ≤ m := fun m hm => Finset.min'_le _ m hm
  have hF1 : ∀ m ∈ search s B, s < m ∧ ∃ a : P B → ℕ, value a = m := by
    intro m hm
    have hm' : m ∈ insert (cap s) ((candidates s B).filter (s < ·)) := hm
    rcases Finset.mem_insert.mp hm' with h | h
    · subst h
      exact ⟨hcap, hcapval⟩
    · obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm1
      exact ⟨hm2, _, ha⟩
  have h4 : Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
    simp only [Fintype.card_pi, Fintype.card_fin]
  obtain ⟨h1, a0, ha0⟩ := hF1 _ hmem
  refine ⟨h1, ⟨a0, ha0⟩, ?_, h4, ?_⟩
  · intro a ha
    by_cases hc : cap s ≤ value a
    · have hcs : cap s ∈ search s B := Finset.mem_insert_self _ _
      exact (hle _ hcs).trans hc
    · rw [not_le] at hc
      have hpos : 0 < value a := by omega
      have hbd : ∀ p : P B, a p < Nat.log (p : ℕ) (cap s) + 1 := by
        intro p
        have hpm : (p : ℕ) ∈ (Finset.range (B + 1)).filter Nat.Prime := p.2
        have hp : Nat.Prime (p : ℕ) := (Finset.mem_filter.mp hpm).2
        have hd : (p : ℕ) ^ a p ∣ value a := by
          unfold value
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
        have hp1 := Nat.le_of_dvd hpos hd
        have hp2 := Nat.le_log_of_pow_le hp.one_lt (hp1.trans hc.le)
        omega
      apply hle
      have hc' : value a ∈ candidates s B :=
        Finset.mem_image.mpr ⟨fun p => ⟨a p, hbd p⟩, Finset.mem_univ _, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc', ha⟩)
  · unfold candidates
    exact Finset.card_image_le.trans (Finset.card_univ.trans h4).le
