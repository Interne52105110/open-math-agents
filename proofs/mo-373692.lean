import OMAStatements.S_mo_373692
import Mathlib

/-!
Since `w_j - w_k = 2 (k - j)`, the product defining the tangent Euler class splits into
`∏_{j<k} 2 (k - j) = 2^k k!` and `∏_{j>k} 2 (k - j) = (-1)^i 2^i i!` with `i = 2m + 1 - k`.
This closed form gives the reflection identities, the cancellation of the two sums (by
reflecting the summation index), the Kirwan formula and the `PSL_2` rescaling termwise.
The numerical values are checked by kernel evaluation.
-/

open OMA.S_mo_373692 in
theorem OMA.solution : type_of% @OMA.S_mo_373692.main := by
  have hs : ∀ (n : ℕ) (F : ℕ → ℚ), prodFin (n + 1) F = prodFin n F * F n := fun _ _ => rfl
  have hf : ∀ n : ℕ, fact (n + 1) = (n + 1) * fact n := fun _ => rfl
  have hf0 : ((fact 0 : ℕ) : ℚ) = 1 := Nat.cast_one
  have hfpos : ∀ n, 0 < fact n := by
    intro n
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih => rw [hf]; exact Nat.mul_pos (Nat.succ_pos n) ih
  have hfne : ∀ n, ((fact n : ℕ) : ℚ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hfpos n).ne'
  have hsR : ∀ (n : ℕ) (F : ℕ → ℚ), sumFin n F = ∑ i ∈ Finset.range n, F i := by
    intro n F
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
  have hP : ∀ (c : ℚ) (k : ℕ) (g : ℕ → ℚ), g k = 1 → (∀ j, j ≠ k → g j = c * ((k : ℚ) - j)) →
      ∀ i, prodFin (k + 1 + i) g = c ^ k * fact k * ((-1) ^ i * c ^ i * fact i) := by
    intro c k g hg1 hg
    have hA : ∀ n d, k = n + d → prodFin n g * fact d = c ^ n * fact k := by
      intro n
      induction n with
      | zero =>
        intro d hd
        rw [hd, zero_add]
        show (1 : ℚ) * _ = _
        ring
      | succ n ih =>
        intro d hd
        have h1 := ih (d + 1) (by omega)
        rw [hf] at h1
        push_cast at h1
        have hk : (k : ℚ) = n + 1 + d := by exact_mod_cast hd
        rw [hs, hg n (by omega)]
        linear_combination c * h1 + (prodFin n g * c * fact d) * hk
    intro i
    induction i with
    | zero =>
      have h0 := hA k 0 (by omega)
      rw [hf0, mul_one] at h0
      show prodFin k g * g k = _
      rw [hg1, hf0, h0]
      ring
    | succ i ih =>
      show prodFin (k + 1 + i) g * g (k + 1 + i) = _
      rw [ih, hg (k + 1 + i) (by omega), hf]
      push_cast
      ring
  have hsign : ∀ i k m : ℕ, i + k = 2 * m + 1 → (-1 : ℚ) ^ i = (-1) ^ (k + 1) := by
    intro i k m h
    have h1 : (-1 : ℚ) ^ i * (-1) ^ (k + 1) = 1 := by
      rw [← pow_add, show i + (k + 1) = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have h2 : ((-1 : ℚ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linear_combination (-(-1 : ℚ) ^ i) * h2 + (-1 : ℚ) ^ (k + 1) * h1
  have hw : ∀ m j k : ℕ, sl2Weight m j - sl2Weight m k = 2 * ((k : ℚ) - j) := by
    intro m j k
    unfold sl2Weight
    ring
  have hTE : ∀ m k, k ≤ 2 * m + 1 → tangentEuler m k =
      2 ^ k * fact k * ((-1) ^ (2 * m + 1 - k) * 2 ^ (2 * m + 1 - k) * fact (2 * m + 1 - k)) := by
    intro m k hk
    unfold tangentEuler
    rw [show 2 * m + 2 = k + 1 + (2 * m + 1 - k) by omega]
    refine hP 2 k (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k) ?_ ?_ _
    · simp
    · intro j hj
      simp only [if_neg hj, hw]
  have hform : ∀ m k, k ≤ 2 * m + 1 → tangentEuler m k =
      (-1) ^ (k + 1) * 2 ^ (2 * m + 1) * fact k * fact (2 * m + 1 - k) := by
    intro m k hk
    rw [hTE m k hk, hsign (2 * m + 1 - k) k m (by omega)]
    have h2 : (2 : ℚ) ^ (2 * m + 1) = 2 ^ k * 2 ^ (2 * m + 1 - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2]
    ring
  have hTne : ∀ m k, k ≤ 2 * m + 1 → tangentEuler m k ≠ 0 := by
    intro m k hk
    rw [hform m k hk]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by norm_num))) (hfne _)) (hfne _)
  have hwrefl : ∀ m k, k ≤ 2 * m + 1 → sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := by
    intro m k hk
    unfold sl2Weight
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hTrefl : ∀ m k, k ≤ 2 * m + 1 → tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
    intro m k hk
    rw [hform m k hk, hform m (2 * m + 1 - k) (by omega),
      show 2 * m + 1 - (2 * m + 1 - k) = k by omega, pow_succ (-1 : ℚ) (2 * m + 1 - k),
      hsign (2 * m + 1 - k) k m (by omega)]
    ring
  have hresrefl : ∀ m k, k ≤ 2 * m + 1 →
      fixedPointResidue m (2 * m + 1 - k) = -fixedPointResidue m k := by
    intro m k hk
    unfold fixedPointResidue
    rw [hwrefl m k hk, hTrefl m k hk, Even.neg_pow ⟨m - 1, by omega⟩, div_neg]
  have P1 : Part1 := by
    intro m _
    refine ⟨fun k hk => ⟨hform m k hk, hTne m k hk⟩, fun k hk => ⟨hwrefl m k hk, hTrefl m k hk⟩, ?_⟩
    unfold jkPositiveSum jkNegativeSum
    rw [hsR, hsR]
    have h : ∑ k ∈ Finset.range (m + 1), fixedPointResidue m (m + 1 + k) =
        ∑ k ∈ Finset.range (m + 1), -fixedPointResidue m (m + 1 - 1 - k) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have := Finset.mem_range.mp hk
      rw [show m + 1 + k = 2 * m + 1 - (m + 1 - 1 - k) by omega]
      exact hresrefl m _ (by omega)
    rw [h, Finset.sum_neg_distrib, Finset.sum_range_reflect (fixedPointResidue m) (m + 1)]
    ring
  have hkir : ∀ (W K I s A B P : ℚ), K ≠ 0 → I ≠ 0 → P ≠ 0 → A ≠ 0 → B ≠ 0 → s * s = 1 →
      A * B = P * 4 → 4 * (W / (A * K * (s * B * I))) = s * W / (P * K * I) := by
    intro W K I s A B P hK hI hP0 hA hB hss hAB
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hss
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (mul_ne_zero hA hK)
      (mul_ne_zero (mul_ne_zero hs0 hB) hI)) (mul_ne_zero (mul_ne_zero hP0 hK) hI)]
    linear_combination (-(s * s * W * K * I)) * hAB + (-(4 * W * P * K * I)) * hss
  have hpsl : ∀ (W K I s A B E : ℚ), K ≠ 0 → I ≠ 0 → s ≠ 0 → A ≠ 0 → B ≠ 0 → E ≠ 0 →
      A * B = E * 8 →
      1 / 2 * (W / E / (1 * K * (s * 1 * I))) = 4 * (W / (A * K * (s * B * I))) := by
    intro W K I s A B E hK hI hs0 hA hB hE hAB
    rw [div_div, mul_div_assoc', mul_div_assoc', div_eq_div_iff
      (mul_ne_zero hE (mul_ne_zero (mul_ne_zero one_ne_zero hK)
        (mul_ne_zero (mul_ne_zero hs0 one_ne_zero) hI)))
      (mul_ne_zero (mul_ne_zero hA hK) (mul_ne_zero (mul_ne_zero hs0 hB) hI))]
    linear_combination (1 / 2 * W * K * s * I) * hAB
  have P2 : Part2 := by
    intro m hm
    refine ⟨?_, ?_⟩
    · unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
      rw [hsR, hsR, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkm := Finset.mem_range.mp hk
      unfold fixedPointResidue
      rw [hTE m k (by omega), hsign (2 * m + 1 - k) k m (by omega)]
      have hss : (-1 : ℚ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
        rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by ring, pow_mul]
        norm_num
      have hAB : (2 : ℚ) ^ k * 2 ^ (2 * m + 1 - k) = 2 ^ (2 * m - 1) * 4 := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
      exact hkir _ _ _ _ _ _ _ (hfne _) (hfne _) (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) hss hAB
    · unfold psl2IntersectionNumber sl2IntersectionNumber jkPositiveSum
      rw [hsR, hsR, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkm := Finset.mem_range.mp hk
      have hprod : prodFin (2 * m + 2) (fun j => if j = k then 1 else
          sl2Weight m j / 2 - sl2Weight m k / 2) =
          1 ^ k * fact k * ((-1) ^ (2 * m + 1 - k) * 1 ^ (2 * m + 1 - k) * fact (2 * m + 1 - k)) := by
        rw [show 2 * m + 2 = k + 1 + (2 * m + 1 - k) by omega]
        refine hP 1 k (fun j => if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2)
          ?_ ?_ _
        · simp
        intro j hj
        simp only [if_neg hj]
        unfold sl2Weight
        ring
      unfold fixedPointResidue
      rw [hprod, hTE m k (by omega), div_pow, one_pow, one_pow,
        hsign (2 * m + 1 - k) k m (by omega)]
      have hAB : (2 : ℚ) ^ k * 2 ^ (2 * m + 1 - k) = 2 ^ (2 * m - 2) * 8 := by
        rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
      exact hpsl _ _ _ _ _ _ _ (hfne _) (hfne _) (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) hAB
  have P3 : Part3 := by
    unfold Part3
    decide +kernel
  have P4 : Part4 := by
    unfold Part4
    decide +kernel
  exact ⟨P1, P2, P3, P4⟩
