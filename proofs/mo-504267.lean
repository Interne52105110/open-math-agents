import OMAStatements.S_mo_504267
import Mathlib

/-!
For a prime p, X^2 + 1 has degree 2 over ZMod p, so it is irreducible iff it has no root, i.e.
iff -1 is not a square, i.e. iff p % 4 = 3. By Dirichlet's theorem there are infinitely many
primes congruent to 1 and to 3 modulo 4.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  have key : ∀ p : ℕ, p.Prime → (Irreducible (X ^ 2 + 1 : (ZMod p)[X]) ↔ p % 4 = 3) := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    have hd : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
      rw [← C_1, natDegree_X_pow_add_C]
    have h0 : (X ^ 2 + 1 : (ZMod p)[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hd
      exact absurd hd (by norm_num)
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num),
      Multiset.eq_zero_iff_forall_notMem]
    constructor
    · intro h
      by_contra hne
      obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff).2 hne
      refine h r ((mem_roots h0).2 ?_)
      simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
      linear_combination -1 * hr
    · intro h3 r hr
      have hr' := (mem_roots h0).1 hr
      simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hr'
      exact (ZMod.exists_sq_eq_neg_one_iff).1 ⟨r, by linear_combination -1 * hr'⟩ h3
  have h3unit : IsUnit (3 : ZMod 4) := IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide)
  refine ⟨(Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 1) isUnit_one).mono ?_,
    (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3) h3unit).mono ?_⟩
  · rintro p ⟨hp, hp1⟩
    refine ⟨hp, fun hirr => ?_⟩
    have h3 := (key p hp).1 hirr
    have hv := ZMod.val_natCast 4 p
    rw [hp1] at hv
    have hm : p % 4 = 1 := hv.symm.trans rfl
    omega
  · rintro p ⟨hp, hp3⟩
    refine ⟨hp, (key p hp).2 ?_⟩
    have hv := ZMod.val_natCast 4 p
    rw [hp3] at hv
    exact hv.symm.trans rfl
