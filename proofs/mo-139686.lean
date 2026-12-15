import OMAStatements.S_mo_139686
import Mathlib

/-!
Multiplication by F followed by reduction modulo the square is onto.
Cancellation identifies its kernel with the principal ideal.
The overlap formula follows by cancellation as well.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139686.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ F hF I
    let J := Submodule.comap I.subtype (I ^ 2)
    constructor
    · intro a ha x
      obtain ⟨y, rfl⟩ := J.mkQ_surjective x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change a * (y : R) ∈ I ^ 2
      rw [pow_two]
      exact Ideal.mul_mem_mul ha y.property
    · let v : I := ⟨F, Ideal.subset_span (Set.mem_singleton F)⟩
      let g := J.mkQ.comp (LinearMap.toSpanSingleton R I v)
      have hs : Function.Surjective g := by
        intro x
        obtain ⟨y, rfl⟩ := J.mkQ_surjective x
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp y.property
        refine ⟨r, congrArg J.mkQ (Subtype.ext ?_)⟩
        change r * F = (y : R)
        exact (mul_comm r F).trans hr.symm
      have hk : LinearMap.ker g = I := by
        ext r
        rw [LinearMap.mem_ker, show g r = J.mkQ (r • v) from rfl,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change r * F ∈ Ideal.span {F} ^ 2 ↔ r ∈ Ideal.span {F}
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
          pow_two, mul_comm r F, mul_dvd_mul_iff_left hF]
      have e := g.quotKerEquivOfSurjective hs
      rw [hk] at e
      exact ⟨e⟩
  · intro R _ _ f A B u x y k hB hA hx hy
    apply mul_left_cancel₀ (pow_ne_zero k hB)
    rw [← hy, hx, hA, mul_pow]
    ring
  · intro k c _ h
    by_contra! hc
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by simp) hc)) h
