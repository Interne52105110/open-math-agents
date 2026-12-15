import OMAStatements.S_mo_195245
import Mathlib

/-!
Compare signatures or cancel the common summand. In a finite monoid
where any two nonsphere summands give an absorbing element, cancellation fails.
For the lens criterion coprimality rules out divisibility of twice q.
-/

open OMA.S_mo_195245 in
theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, by unfold LensOrientedEquiv; decide⟩⟩
  · intro S O M N
    exact ⟨Or.inr (O.rev_csum M N).symm, Or.inr (by rw [O.rev_csum, O.rev_rev])⟩
  · intro S O sig add neg
    constructor
    · intro M h e
      have t := neg M
      rw [e] at t
      omega
    · intro M N hm hn e
      rcases e with e | e
      · have t := congrArg sig e
        rw [add, add, neg] at t
        omega
      · have t := congrArg sig e
        rw [add, neg, add, neg] at t
        omega
  · intro S O cancel M N hm hn e
    rcases e with e | e
    · exact hn (cancel M _ _ e.symm)
    · rw [O.rev_csum, O.rev_rev, O.csum_comm M, O.csum_comm (O.rev M)] at e
      exact hm (cancel N _ _ e.symm)
  · let O : OrientedManifoldMonoid (Fin 4) :=
      ⟨fun a b => if a = 0 then b else if b = 0 then a else 3, 0,
       fun a => if a = 1 then 2 else if a = 2 then 1 else a,
       by decide, by decide, by decide, by decide, by decide, by decide⟩
    refine ⟨Fin 4, O, 1, 1, ?_, ?_, Or.inl rfl⟩ <;> (change (2 : Fin 4) ≠ 1; decide)
  · intro p q hp hq
    unfold LensOrientedEquiv
    rw [show q * -q - 1 = -(q*q+1) by ring, ← Int.dvd_iff_emod_eq_zero,
      ← Int.dvd_iff_emod_eq_zero, Int.dvd_neg, ← Int.dvd_iff_emod_eq_zero]
    refine or_iff_right (fun h => ?_)
    rw [show q - -q = q * 2 by ring] at h
    have d : (p : ℤ) ∣ 2 := Int.dvd_of_dvd_mul_right_of_gcd_one h (by
      rw [Int.gcd_def, Int.natAbs_natCast]
      exact hq)
    have le := Int.le_of_dvd (by decide : (0 : ℤ) < 2) d
    omega
