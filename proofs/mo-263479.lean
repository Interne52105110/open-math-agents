import OMAStatements.S_mo_263479
import Mathlib

/-!
Split the spectral weight into the lower exponent and a bounded factor.
A single mode attains equality. For the last estimate use 1+n² ≤ 2n².
-/

theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  constructor
  · intro l c S s t L hl hst hL
    have splitpow (x : ℝ) (hx : 0 ≤ x) :
        (1+x)^t = (1+x)^(t-s) * (1+x)^s := by
      rw [← Real.rpow_add (by linarith : 0 < 1+x), sub_add_cancel]
    constructor
    · rw [Finset.mul_sum]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k => l k ≤ L) S) (by
          intro k _ _
          have := hl k
          positivity))
      apply Finset.sum_le_sum
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have hx := hl k
      rw [splitpow _ hx, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) (by linarith) (sub_nonneg.mpr hst)) (by positivity)
    · intro k hk he e
      have hmem : k ∈ S.filter (fun j => l j ≤ L) := Finset.mem_filter.mpr ⟨hk,he.le⟩
      rw [Finset.sum_eq_single_of_mem k hmem, Finset.sum_eq_single_of_mem k hk]
      · simp [e, he, splitpow L hL]
      · intro j _ hj
        simp [e,hj]
      · intro j _ hj
        simp [e,hj]
  · intro d p s n hd hp hs hn t
    have hn' : 0 < n := by linarith
    have ht : 0 ≤ t-s := sub_nonneg.mpr (hs.trans (mul_nonneg hd
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp))))
    rw [← Real.rpow_mul (by positivity), ← div_eq_mul_one_div]
    calc
      _ ≤ (2 * n^2) ^ ((t-s)/2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast_mul hn'.le, show ((2 : ℕ) : ℝ) * ((t-s)/2) = t-s by
            push_cast; ring]
