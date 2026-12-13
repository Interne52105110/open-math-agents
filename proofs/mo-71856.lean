import OMAStatements.S_mo_71856
import Mathlib

/-!
Combine the Euler products at 2, 3 and 6 prime by prime.
Evaluate the even zeta values using the sixth Bernoulli number.
-/

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have b6 : bernoulli 6 = 1 / 42 := by
    have b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), bernoulli'_def]
    norm_num [Finset.sum_range_succ, b5, Nat.choose]
  have z6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
    norm_num [b6, Nat.factorial] at h
    rw [h]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : riemannZeta 6 ≠ 0 := by rw [z6]; exact div_ne_zero (pow_ne_zero _ hpi) (by norm_num)
  have he (n : ℕ) (hn' : 1 < n) :
      HasProd (fun p : Nat.Primes => (1 - ((p : ℂ) ^ n)⁻¹)⁻¹) (riemannZeta n) := by
    have hr : 1 < (n : ℂ).re := by simp only [Complex.natCast_re]; exact_mod_cast hn'
    simpa only [Complex.cpow_neg, Complex.cpow_natCast] using riemannZeta_eulerProduct_hasProd hr
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have h6 := he 6 (by decide)
  norm_num only [Nat.cast_ofNat] at h2 h3 h6
  have prod : HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))
      (riemannZeta 2 * riemannZeta 3 / riemannZeta 6) := by
    apply ((h2.mul h3).div₀ h6 hn).congr_fun
    intro p
    have hp := p.property.one_lt
    have hx : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have ha : 1 - (p : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hp.ne
    have hb : (p : ℂ) ^ 2 - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (one_lt_pow₀ hp (by decide : (2 : ℕ) ≠ 0)).ne'
    have hc : (p : ℂ) ^ 3 - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (one_lt_pow₀ hp (by decide : (3 : ℕ) ≠ 0)).ne'
    have sub (k : ℕ) : 1 - ((p : ℂ) ^ k)⁻¹ = ((p : ℂ) ^ k - 1) / (p : ℂ) ^ k := by
      rw [sub_div, div_self (pow_ne_zero _ hx), one_div]
    rw [sub 2, sub 3, sub 6, div_inv_eq_mul, inv_div, inv_div]
    field_simp
    ring
  rw [prod.tprod_eq, riemannZeta_two, z6]
  field_simp
  ring
