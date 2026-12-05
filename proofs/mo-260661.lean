import OMAStatements.S_mo_260661
import Mathlib

/-!
Let `a n` be a `2^n`-th root of the variable `t` in the algebraic closure. In characteristic two,
`σ (a n) = a n` for every automorphism, because `(σ (a n) - a n)^(2^n) = σ t - t = 0`. The classes of
the `a n` in the quotient are pairwise distinct: if `a (n+i+1) = c * a n` with `c ∈ K`, then
raising to the power `2^(n+i+1)` gives `c^(2^(n+i+1)) * t^(2^(i+1)) = t` in `K`, and comparing
degrees gives an even integer equal to one.
-/

open OMA.S_mo_260661 in
theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  have hex : ∀ n : ℕ, ∃ z : L, z ^ (2 ^ n) = algebraMap K L RatFunc.X :=
    fun n => IsAlgClosed.exists_pow_nat_eq _ (by positivity)
  choose a ha using hex
  have hX0 : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  have ha0 : ∀ n, a n ≠ 0 := by
    intro n h
    have h2 := ha n
    rw [h, zero_pow (by positivity), eq_comm, map_eq_zero] at h2
    exact hX0 h2
  have hfix : ∀ n, Units.mk0 (a n) (ha0 n) ∈ fixedUnits := by
    intro n
    show ∀ σ : L ≃ₐ[K] L, σ (a n) = a n
    intro σ
    have h : (σ (a n) - a n) ^ (2 ^ n) = 0 := by
      rw [sub_pow_char_pow (p := 2), ← map_pow, ha n, AlgEquiv.commutes, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  let x : ℕ → fixedUnits := fun n => ⟨Units.mk0 (a n) (ha0 n), hfix n⟩
  have hdeg : ∀ y : K, y ≠ 0 → ∀ m : ℕ, RatFunc.intDegree (y ^ m) = m * RatFunc.intDegree y := by
    intro y hy m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy) hy, ih]
      push_cast
      ring
  have hkey : ∀ n i : ℕ, (QuotientGroup.mk (x n) : fixedUnits ⧸ restriction.range) ≠
      QuotientGroup.mk (x (n + i + 1)) := by
    intro n i h
    rw [QuotientGroup.eq] at h
    obtain ⟨c, hc⟩ := h
    have e : algebraMap K L (c : K) = (a n)⁻¹ * a (n + i + 1) := by
      have h3 := congrArg (fun y : fixedUnits => ((y : Lˣ) : L)) hc
      exact h3
    have e2 : algebraMap K L (c : K) * a n = a (n + i + 1) := by
      rw [e, mul_comm, ← mul_assoc, mul_inv_cancel₀ (ha0 n), one_mul]
    have e3 : algebraMap K L ((c : K) ^ (2 ^ (n + i + 1)) * RatFunc.X ^ (2 ^ (i + 1))) =
        algebraMap K L RatFunc.X := by
      calc algebraMap K L ((c : K) ^ (2 ^ (n + i + 1)) * RatFunc.X ^ (2 ^ (i + 1)))
          = (algebraMap K L c) ^ (2 ^ (n + i + 1)) * ((a n) ^ (2 ^ n)) ^ (2 ^ (i + 1)) := by
            rw [map_mul, map_pow, map_pow, ha n]
        _ = (algebraMap K L c * a n) ^ (2 ^ (n + i + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_add, add_assoc]
        _ = algebraMap K L RatFunc.X := by rw [e2, ha]
    have e4 := (algebraMap K L).injective e3
    have hc0 : (c : K) ≠ 0 := c.ne_zero
    have h1 := congrArg RatFunc.intDegree e4
    rw [RatFunc.intDegree_mul (pow_ne_zero _ hc0) (pow_ne_zero _ hX0), hdeg _ hc0, hdeg _ hX0,
      RatFunc.intDegree_X] at h1
    push_cast at h1
    rw [pow_succ, pow_succ] at h1
    have h5 : (2 : ℤ) * (2 ^ (n + i) * RatFunc.intDegree (c : K) + 2 ^ i) = 1 := by
      linarith
    omega
  refine Infinite.of_injective (fun n => (QuotientGroup.mk (x n) : fixedUnits ⧸ restriction.range)) ?_
  intro n m h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact hkey n i h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact hkey m i h.symm
