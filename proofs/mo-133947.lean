import OMAStatements.S_mo_133947
import Mathlib

/-!
Clear denominators and differentiate in the polynomial ring. The denominator of x divides the p-th power of its numerator, hence is constant. Degree comparison then forces x to vanish. Over the extension the inverse parameter is y plus α times x.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_133947.main := by
  intro K _ p _ _ hp
  constructor
  · intro x y he
    have hpoly : y.num^p*x.denom^p + X*x.num^p*y.denom^p =
        (x.num*x.denom^(p-1))*y.denom^p := by
      apply RatFunc.algebraMap_injective
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
      have h (z : RatFunc K) : algebraMap K[X] (RatFunc K) z.num =
          z * algebraMap K[X] (RatFunc K) z.denom :=
        (div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom
      rw [h x, h y, mul_pow, mul_pow, he]
      have e (b : RatFunc K) : b * b^(p-1) = b^p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      rw [mul_assoc x _ (_ ^ (p-1)), e]
      ring
    have dp (z : K[X]) : derivative (z^p) = 0 := by
      rw [derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul]
    have h := congrArg derivative hpoly
    simp only [map_add, derivative_mul, dp, derivative_X, one_mul, mul_zero,
      zero_mul, add_zero, zero_add] at h
    have eq : x.num^p = derivative x.num*x.denom^(p-1) +
        x.num*derivative (x.denom^(p-1)) :=
      mul_right_cancel₀ (pow_ne_zero p y.denom_ne_zero) h
    have dv : x.denom ∣ x.num^p := by
      rw [eq, derivative_pow]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _) _)
    have hu := x.isCoprime_num_denom.symm.pow_right.isUnit_of_dvd dv
    have hd := natDegree_eq_zero_of_isUnit hu
    have hz : (x.denom^(p-1)).natDegree = 0 := by rw [natDegree_pow, hd, mul_zero]
    rw [derivative_of_natDegree_zero hz, mul_zero, add_zero] at eq
    have hl := natDegree_mul_le (p := derivative x.num) (q := x.denom^(p-1))
    rw [← eq, natDegree_pow, hz, add_zero] at hl
    have hn : x.num.natDegree = 0 := by
      by_contra hn
      have hh := natDegree_derivative_lt hn
      nlinarith
    rw [derivative_of_natDegree_zero hn, zero_mul] at eq
    have hx := RatFunc.num_eq_zero_iff.mp (eq_zero_of_pow_eq_zero eq)
    rw [hx, zero_pow (by omega : p ≠ 0), mul_zero, sub_zero] at he
    exact ⟨hx, eq_zero_of_pow_eq_zero he⟩
  intro L _ _ a ha
  have : CharP L p := charP_of_injective_algebraMap' (RatFunc K) p
  refine ⟨{
    toFun := fun u => ⟨(u^p,u-a*u^p), ?_⟩
    invFun := fun z => z.val.2+a*z.val.1
    left_inv := fun u => sub_add_cancel _ _
    right_inv := ?_ }⟩
  · change (u-a*u^p)^p = u^p - _ * (u^p)^p
    rw [sub_pow_char, mul_pow, ha]
  intro z
  have h : (z.val.2+a*z.val.1)^p = z.val.1 := by
    rw [add_pow_char, mul_pow, ha, z.property, sub_add_cancel]
  apply Subtype.ext
  change ((z.val.2+a*z.val.1)^p,z.val.2+a*z.val.1-a*(z.val.2+a*z.val.1)^p) = z.val
  rw [h, add_sub_cancel_right]
