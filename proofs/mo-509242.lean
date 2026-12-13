import OMAStatements.S_mo_509242
import Mathlib

/-!
A strictly larger exponent violates the bound at a sufficiently large integer. Disjoint supports reduce the power of the sum to a sum of powers.
-/

open OMA.S_mo_509242 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_509242.main := by
  have growth (x y A B C : ℝ) (hb : 0 < B)
      (h : ∀ n : ℕ, 1 ≤ n → B * (n : ℝ)^x ≤ C * (A * (n : ℝ)^y)) : x ≤ y := by
    by_contra! hxy
    have hd := sub_pos.mpr hxy
    let z := max (C * A / B) 0
    have hz : 0 ≤ z := le_max_right _ _
    obtain ⟨n, hn⟩ := exists_nat_gt (z ^ (x-y)⁻¹)
    have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    have hlt := Real.rpow_lt_rpow (by positivity) hn hd
    rw [Real.rpow_inv_rpow hz hd.ne', Real.rpow_sub hn'] at hlt
    have h1 := (lt_div_iff₀ (by positivity : 0 < (n : ℝ)^y)).mp
      (lt_of_le_of_lt (le_max_left (C * A / B) 0) hlt)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb] at h1
    have hn1 : 0 < n := by exact_mod_cast hn'
    linarith [h n hn1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d s t p q A B C _ hb _ h
    exact growth _ _ A B C hb fun n hn => h n (by exact_mod_cast hn)
  · intro X _ μ N r I f hr hi hd hf he
    have eq (x : X) : |∑ i, f i x| ^ r = ∑ i, |f i x| ^ r := by
      by_cases h : ∃ i, f i x ≠ 0
      · obtain ⟨i, h⟩ := h
        have hz (j : Fin N) (_ : j ∈ Finset.univ) (hne : j ≠ i) : f j x = 0 := by
          by_contra hj
          exact Set.disjoint_left.mp (hd j i hne) (show x ∈ Function.support (f j) from hj) h
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) hz,
          Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j hj hji => by
            rw [hz j hj hji, abs_zero, Real.zero_rpow hr.ne'])]
      · push Not at h
        simp [h, Real.zero_rpow hr.ne']
    simp_rw [eq]
    rw [integral_finsetSum _ (fun i _ => hf i)]
    simp [he, Real.mul_rpow (Nat.cast_nonneg N) hi]
  · intro p q A B C hp hq _ hb _ h
    exact (one_div_le_one_div hq hp).mp (growth _ _ A B C hb h)
  · intro d s t p q hp hq h
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d) hp hq]
