import OMAStatements.S_mo_395553
import Mathlib

/-!
The quotient surjection is injective by the Orzech property and the two bases.
Cancel the regular factor directly and apply Vieta to the product of linear terms.
-/

open OMA.S_mo_395553 in
theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_,?_,?_⟩
  · intro R A _ _ _ I J e f
    constructor
    · intro h
      have le : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
      have := Module.Finite.equiv f.symm
      have inj : Function.Injective (Ideal.Quotient.factor le) :=
        OrzechProperty.injective_of_surjective_of_injective
          (e.trans f.symm).toLinearMap (Ideal.Quotient.factorₐ R le).toLinearMap
          (e.trans f.symm).injective (Ideal.Quotient.factor_surjective le)
      apply le_antisymm le
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply inj
      rw [Ideal.Quotient.factor_mk, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    · rintro rfl x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro A _ g f hg
    constructor
    · intro x y
      rw [← mul_sub]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨a,hg _ _ (ha.trans (mul_assoc g f a))⟩
      · rintro ⟨a,ha⟩
        exact ⟨a,by rw [ha,mul_assoc]⟩
    · intro z
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x,by rw [sub_self]; exact dvd_zero _⟩
      · rintro ⟨x,a,h⟩
        exact ⟨f*a+x,by rw [mul_add,← mul_assoc,← h,sub_add_cancel]⟩
  · intro B _ r hr
    have e (roots : Fin d → B) : pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i := by
      simpa only [Finset.card_univ, Fintype.card_fin, pushClass] using
        Finset.prod_X_add_C_coeff Finset.univ roots (k := r) (by simpa using hr)
    exact ⟨e,fun l diag => e (graphRoot l diag)⟩
