import OMAStatements.S_mo_33670
import Mathlib

/-!
Compact divisors have finite support. The sine zeros at multiples of pi
are simple, and the order of a constant detects exactly its vanishing.
-/

open OMA.S_mo_33670  in
theorem OMA.solution : type_of% @OMA.S_mo_33670.main := by
  have hs : AnalyticOnNhd ℂ Complex.sin Set.univ := fun _ _ => Complex.analyticAt_sin
  refine ⟨?_, ⟨hs.meromorphicOn.inv, ?_⟩, ?_⟩
  · intro f S hf K hk hc
    exact ⟨fun z hz => hf z (hk hz), ((MeromorphicOn.divisor f K).finiteSupport hc).subset
      fun _ h => ne_of_lt h⟩
  · intro h
    let a := fun n : ℕ => (n : ℂ) * Real.pi
    have inj : Function.Injective a := by
      intro i j e
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hp e)
    apply (Set.infinite_range_of_injective inj)
    apply h.2.subset
    rintro _ ⟨n, rfl⟩
    have hz : Complex.sin (a n) = 0 := Complex.sin_nat_mul_pi n
    have hd : deriv Complex.sin (a n) ≠ 0 := by
      rw [Complex.deriv_sin]
      intro e
      have t := Complex.sin_sq_add_cos_sq (a n)
      simp [hz, e] at t
    have he := Complex.analyticAt_sin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd
    change MeromorphicOn.divisor (Complex.sin)⁻¹ Set.univ (a n) < 0
    rw [MeromorphicOn.divisor_inv]
    change -MeromorphicOn.divisor Complex.sin Set.univ (a n) < 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hs (Set.mem_univ _), he]
    change -(WithTop.untop₀ (↑(1 : ℤ))) < 0
    norm_num
  · intro c
    have hw : Window c = {c} := by
      ext z
      by_cases h : z = c
      · simp [Window, h, meromorphicOrderAt_const]
      · simp [Window, meromorphicOrderAt_const, sub_ne_zero.mpr h, h]
    refine ⟨⟨fun _ _ => analyticAt_const.meromorphicAt, ?_⟩, hw, ?_⟩
    · simp [MeromorphicOn.divisor_const]
    · rw [hw]
      exact not_isOpen_singleton c
