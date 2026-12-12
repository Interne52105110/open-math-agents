import OMAStatements.S_mo_489771
import Mathlib

/-!
The recursive sum is a Finset sum over range (n+1) and the recursive binomial is
Nat.choose, so the binomial statements are add_pow. Evaluating a basis polynomial
of index n at x gives x^n when n is within the degree bound, which turns both
convolutions into evaluations. The p-local units are closed under products (Euclid
property) and inverses (swap numerator and denominator, moving the sign).
-/

open OMA.S_mo_489771 in
theorem OMA.solution : type_of% @OMA.S_mo_489771.main := by
  have hsum : ∀ (n : ℕ) (f : ℕ → ℚ), sumUpTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
    intro n f
    induction n with
    | zero =>
      show f 0 = _
      simp
    | succ n ih =>
      show sumUpTo n f + f (n + 1) = _
      rw [ih, Finset.sum_range_succ _ (n + 1)]
  have hb : ∀ n k : ℕ, binom n k = Nat.choose n k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        show binom n k + binom n (k + 1) = _
        rw [ih, ih, Nat.choose_succ_succ]
  have hbasis : ∀ (N n : ℕ) (x : ℚ), n ≤ N → evalPoly N (basis n) x = x ^ n := by
    intro N n x hn
    show sumUpTo N (fun j => basis n j * x ^ j) = x ^ n
    rw [hsum]
    have h : ∀ j ∈ Finset.range (N + 1), basis n j * x ^ j = if j = n then x ^ n else 0 := by
      intro j _
      show (if j = n then (1 : ℚ) else 0) * x ^ j = _
      split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
  have h5 : ∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convMul N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c =
        evalPoly N c (k * ℓ) := by
    intro N c k ℓ
    show sumUpTo N (fun n => c n * evalPoly N (basis n) k * evalPoly N (basis n) ℓ) =
      sumUpTo N (fun n => c n * (k * ℓ) ^ n)
    rw [hsum, hsum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    show c n * evalPoly N (basis n) k * evalPoly N (basis n) ℓ = c n * (k * ℓ) ^ n
    rw [hbasis N n k hn', hbasis N n ℓ hn', mul_pow]
    ring
  have h6 : ∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convAdd N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c =
        evalPoly N c (k + ℓ) := by
    intro N c k ℓ
    show sumUpTo N (fun n => c n * sumUpTo n (fun i => (binom n i : ℚ) *
        evalPoly N (basis i) k * evalPoly N (basis (n - i)) ℓ)) =
      sumUpTo N (fun n => c n * (k + ℓ) ^ n)
    rw [hsum, hsum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    show c n * sumUpTo n (fun i => (binom n i : ℚ) *
        evalPoly N (basis i) k * evalPoly N (basis (n - i)) ℓ) = c n * (k + ℓ) ^ n
    rw [hsum, add_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    show (binom n i : ℚ) * evalPoly N (basis i) k * evalPoly N (basis (n - i)) ℓ =
      k ^ i * ℓ ^ (n - i) * (n.choose i : ℚ)
    rw [hbasis N i k (by omega), hbasis N (n - i) ℓ (by omega), hb]
    ring
  refine ⟨?_, ?_, ?_, ?_, h5, h6, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u m v _ hm
    have e : u⁻¹ * v = u⁻¹ * m * (m⁻¹ * v) := by
      linear_combination (-u⁻¹ * v) * (mul_inv_cancel₀ hm)
    refine ⟨e, ?_⟩
    intro n
    show (u⁻¹ * v) ^ n = (u⁻¹ * m) ^ n * (m⁻¹ * v) ^ n
    rw [← mul_pow, ← e]
  · intro u m v
    refine ⟨?_, ?_⟩
    · show v - u = (m - u) + (v - m)
      ring
    · intro n
      rw [hsum]
      show (v - u) ^ n =
        ∑ i ∈ Finset.range (n + 1), (binom n i : ℚ) * (m - u) ^ i * (v - m) ^ (n - i)
      have h : v - u = (m - u) + (v - m) := by ring
      rw [h, add_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [hb]
      ring
  · intro u m₁ m₂ v hu h1 h2
    refine ⟨?_, ?_, ?_⟩
    · show u⁻¹ * m₁ * (m₁⁻¹ * m₂ * (m₂⁻¹ * v)) = u⁻¹ * v
      linear_combination (u⁻¹ * v * (m₂ * m₂⁻¹)) * (mul_inv_cancel₀ h1) +
        (u⁻¹ * v) * (mul_inv_cancel₀ h2)
    · show u⁻¹ * m₁ * (m₁⁻¹ * m₂) * (m₂⁻¹ * v) = u⁻¹ * v
      linear_combination (u⁻¹ * v * (m₂ * m₂⁻¹)) * (mul_inv_cancel₀ h1) +
        (u⁻¹ * v) * (mul_inv_cancel₀ h2)
    · exact inv_mul_cancel₀ hu
  · intro u m₁ m₂ v
    refine ⟨?_, ?_, ?_⟩
    · show (m₁ - u) + ((m₂ - m₁) + (v - m₂)) = v - u
      ring
    · show ((m₁ - u) + (m₂ - m₁)) + (v - m₂) = v - u
      ring
    · show u - u = 0
      ring
  · rw [h5 1 (basis 1) 2 3, hbasis 1 1 _ le_rfl]
    norm_num
  · rw [h6 1 (basis 1) 2 3, hbasis 1 1 _ le_rfl]
    norm_num
  · rw [h5 1 (basis 1) 2 3, h6 1 (basis 1) 2 3, hbasis 1 1 _ le_rfl, hbasis 1 1 _ le_rfl]
    norm_num
  · intro p hp
    obtain ⟨hp2, hprime⟩ := hp
    have hmul : ∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y → IsPLocalUnit p (x * y) := by
      rintro x y ⟨a, b, ha0, hb0, ha, hb, hx⟩ ⟨a', b', ha0', hb0', ha', hb', hy⟩
      refine ⟨a * a', b * b', mul_ne_zero ha0 ha0', mul_ne_zero hb0 hb0', ?_, ?_, ?_⟩
      · intro h
        exact (hprime _ _ h).elim ha ha'
      · intro h
        rw [Nat.cast_mul] at h
        exact (hprime _ _ h).elim hb hb'
      · rw [hx, hy, div_mul_div_comm, Int.cast_mul, Nat.cast_mul]
    refine ⟨?_, hmul, ?_, ?_⟩
    · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
      · intro h
        have h' := Int.le_of_dvd one_pos h
        omega
      · intro h
        rw [Nat.cast_one] at h
        have h' := Int.le_of_dvd one_pos h
        omega
      · rw [Int.cast_one, Nat.cast_one, div_one]
    · rintro x ⟨a, b, ha0, hb0, ha, hb, hx⟩
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
      · refine ⟨(b : ℤ), n, Int.natCast_ne_zero.mpr hb0, Int.natCast_ne_zero.mp ha0, hb, ha, ?_⟩
        rw [hx, inv_div, Int.cast_natCast, Int.cast_natCast]
      · refine ⟨-(b : ℤ), n, neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hb0),
          Int.natCast_ne_zero.mp (neg_ne_zero.mp ha0), fun h => hb (dvd_neg.mp h),
          fun h => ha (dvd_neg.mpr h), ?_⟩
        rw [hx, inv_div, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
          div_neg, neg_div]
    · intro N c h x y hx hy
      exact h (x * y) (hmul x y hx hy)
