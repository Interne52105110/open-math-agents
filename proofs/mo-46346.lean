import OMAStatements.S_mo_46346
import Mathlib

/-!
Expand the square in basis coordinates. A finite dimensional algebra is Artinian,
so semisimplicity is equivalent to reducedness, detected by squares.
-/

theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  have coord (x : Fin n → K) (k : Fin n) :
      b.equivFun ((b.equivFun.symm x) ^ 2) k =
      ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k := by
    rw [sq, b.equivFun_symm_apply, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  have test (x : Fin n → K) :
      (∀ k, ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k = 0) ↔
      (b.equivFun.symm x) ^ 2 = 0 := by
    simp_rw [← coord]
    exact ⟨fun h => b.equivFun.injective ((funext h).trans (map_zero b.equivFun).symm),
      fun h k => by rw [h, map_zero]; rfl⟩
  simp_rw [test]
  constructor
  · intro hs x hx
    exact b.equivFun.symm.injective ((IsReduced.eq_zero _ ⟨2,hx⟩).trans
      (map_zero b.equivFun.symm).symm)
  · intro h
    have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
    have : IsReduced A := by
      apply (isReduced_iff_pow_one_lt 2 (by decide)).2
      intro a ha
      have e := h (b.equivFun a) (by rwa [b.equivFun.symm_apply_apply])
      exact b.equivFun.injective (e.trans (map_zero b.equivFun).symm)
    exact IsArtinianRing.isSemisimpleRing_of_isReduced A
