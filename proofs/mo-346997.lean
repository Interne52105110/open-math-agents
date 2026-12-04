import OMAStatements.S_mo_346997
import Mathlib

/-!
Part 1: on each divisor pair (a, b) of n, log n = log a + log b, so D is a derivation.
Part 2: from mu * zeta = 1, D 1 = 0 and D zeta = log we get D mu * zeta + mu * log = 0;
writing Lambda = mu * log and expanding D (mu * log) with part 1 gives the identity
by a linear combination.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346997.main := by
  have hD : ∀ (h : ArithmeticFunction ℝ) (n : ℕ),
      OMA.S_mo_346997.D h n = Real.log n * h n := fun _ _ => rfl
  have hder : ∀ f g : ArithmeticFunction ℝ, OMA.S_mo_346997.D (f * g) =
      OMA.S_mo_346997.D f * g + f * OMA.S_mo_346997.D g := by
    intro f g
    ext n
    simp only [hD, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hab, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hab' : x.1 * x.2 ≠ 0 := by rw [hab]; exact hn
    have ha : x.1 ≠ 0 := left_ne_zero_of_mul hab'
    have hb : x.2 ≠ 0 := right_ne_zero_of_mul hab'
    rw [← hab, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
    ring
  refine ⟨hder, ?_⟩
  have hz : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hD1 : OMA.S_mo_346997.D 1 = 0 := by
    ext n
    rw [hD, ArithmeticFunction.one_apply, ArithmeticFunction.zero_apply]
    split_ifs with h
    · rw [h, Nat.cast_one, Real.log_one, mul_one]
    · rw [mul_zero]
  have hDz : OMA.S_mo_346997.D ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
      ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext n
    rw [hD, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ArithmeticFunction.log_apply]
    split_ifs with h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]
    · rw [Nat.cast_one, mul_one]
  have hdz := hder ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  rw [hz, hD1, hDz] at hdz
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, hder]
  linear_combination
    (-(((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
      ArithmeticFunction.log)) * hdz -
    (OMA.S_mo_346997.D ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) :
      ArithmeticFunction ℝ) * ArithmeticFunction.log) * hz
