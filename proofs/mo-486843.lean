import OMAStatements.S_mo_486843
import Mathlib

/-!
Commuting with the shift and the last matrix unit determines the centralizer.
Transposition reverses products. A conjugator would send two coordinate
vectors into the same one-dimensional common kernel.
-/

open OMA.S_mo_486843 in
theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  have hm : MaximalInSl (@Member K _) := by
    intro A
    constructor
    · rintro ⟨a,b,c,d,rfl⟩
      constructor
      · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, first]
      · rintro _ ⟨e,f,g,h,rfl⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_succ, first] <;> ring
    rintro ⟨ht,h⟩
    have u := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
    have v := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
    replace u := Matrix.ext_iff.mpr u
    replace v := Matrix.ext_iff.mpr v
    have u00 := u 0 0
    have u01 := u 0 1
    have u02 := u 0 2
    have u03 := u 0 3
    have u04 := u 0 4
    have u11 := u 1 1
    have u12 := u 1 2
    have u13 := u 1 3
    have u14 := u 1 4
    have u22 := u 2 2
    have u23 := u 2 3
    have u24 := u 2 4
    have u41 := u 4 1
    have u42 := u 4 2
    have u43 := u 4 3
    have u10 := u 1 0
    have u20 := u 2 0
    have u21 := u 2 1
    have v03 := v 0 3
    have v04 := v 0 4
    simp [Matrix.mul_apply, Fin.sum_univ_succ, first] at u00 u01 u02 u03 u04 u11 u12 u13 u14 u22 u23 u24 u41 u42 u43 u10 u20 u21 v03 v04
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at ht
    have ha : A 0 0 = 0 := by
      linear_combination (ht + 3 * u01 + 2 * u12 + u23 + v04) / 5
    refine ⟨A 0 1, A 0 2, A 0 3, A 0 4, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first] <;>
      simp [← u01, ← u12, ← u23, ← v04, ← u02, ← u03, ← u13,
        ← u11, ← u22, ← u21, ← u00, ← u10, ← u20, ← u04, ← u14, ← u24, ← v03, u41, u42, u43, ha]
  refine ⟨?_, ?_, hm, ?_, ?_⟩
  · exact (Finite.injective_iff_bijective).mp (by unfold Function.Injective; decide)
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro A
    unfold DualMember
    rw [hm, Matrix.trace_transpose]
    apply and_congr_right
    intro _
    constructor
    · intro h B hb
      simpa using congrArg Matrix.transpose (h B.transpose hb).symm
    · intro h B hb
      simpa using congrArg Matrix.transpose (h B.transpose (by simpa using hb)).symm
  rintro ⟨P,Q,hq,h⟩
  have hz (j : Fin 5) (hj : j = 3 ∨ j = 4) (i : Fin 5) (hi : i ≠ 0) : P i j = 0 := by
    obtain ⟨_,⟨a,b,c,d,rfl⟩,hu⟩ := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
    obtain ⟨_,⟨e,f,g,k,rfl⟩,hv⟩ := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
    have x := Matrix.ext_iff.mpr hu 0 j
    have y := Matrix.ext_iff.mpr hu 1 j
    have z := Matrix.ext_iff.mpr hu 2 j
    have w := Matrix.ext_iff.mpr hv 0 j
    rcases hj with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, first] at x y z w <;>
      fin_cases i <;> simp at hi ⊢ <;> symm <;> assumption
  have x := Matrix.ext_iff.mpr hq 3 3
  have y := Matrix.ext_iff.mpr hq 3 4
  have z := Matrix.ext_iff.mpr hq 4 4
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hz 3 (by decide) 1 (by decide), hz 3 (by decide) 2 (by decide), hz 3 (by decide) 3 (by decide), hz 3 (by decide) 4 (by decide), hz 4 (by decide) 1 (by decide), hz 4 (by decide) 2 (by decide), hz 4 (by decide) 3 (by decide), hz 4 (by decide) 4 (by decide)] at x y z
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one x) (right_ne_zero_of_mul_eq_one z)) (mul_eq_zero.mpr y)
