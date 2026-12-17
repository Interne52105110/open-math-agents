import OMAStatements.S_mo_144256
import Mathlib

/-!
Use the level-one rank decomposition in even weights above two.
A positive degree has at least one positive summand with denominator at most six.
-/

open OMA.S_mo_144256 MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_144256.main := by
  have hn (k : ℕ) (hk : 3 ≤ k) (he : Even k) :
      Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) ≠ 0 := by
    rw [ModularForm.rank_eq_one_add_rank_cuspForm hk he]
    exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (bot_le : (0 : Cardinal) ≤ _))
  constructor
  · intro k hk
    refine ⟨by positivity, ⟨?_, ?_⟩, hn _ (by omega) (by exact ⟨6*k, by omega⟩)⟩
    · intro h
      by_cases ho : Odd k
      · exact Or.inr ho
      have he := Nat.not_odd_iff_even.mp ho
      left
      by_contra h2
      rw [even_iff_two_dvd] at he
      exact hn k (by omega) (even_iff_two_dvd.mpr he) h
    · rintro (rfl | ho)
      · exact ModularForm.levelOne_weight_two_rank_zero
      · exact ModularForm.levelOne_odd_weight_rank_zero (by exact_mod_cast ho)
  · intro n m a ha deg h
    obtain ⟨i,hi⟩ : ∃ i, 0 < m i := by
      by_contra! h0
      have hz (i) : m i = 0 := Nat.eq_zero_of_le_zero (h0 i)
      simp [deg, hz] at h
    have hl : (1 : ℚ) ≤ m i := by exact_mod_cast (show 1 ≤ m i from hi)
    have hu : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
    have hp : (0 : ℚ) < a i := by exact_mod_cast (show 0 < a i from (ha i).1)
    calc
      _ ≤ (m i : ℚ) / a i := by rw [le_div_iff₀ hp]; linarith
      _ ≤ deg := Finset.single_le_sum (f := fun j => (m j : ℚ) / a j)
        (fun j _ => by positivity) (Finset.mem_univ i)
