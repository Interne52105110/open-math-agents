import OMAStatements.S_mo_130132
import Mathlib

/-!
Reindex the sum of positive roots by the Weyl permutation, then
pair opposite indices. Each inversion contributes twice its negative
root to the difference. Cancel the nonzero denominator before evaluation.
-/

open OMA.S_mo_130132 in
theorem OMA.solution : type_of% @OMA.S_mo_130132.main := by
  classical
  intro n ι _ P _ _ b p f _ _ μ _ W C hW hC s
  let _ := P.indexNeg
  have rn (i : ι) : P.root (-i) = -P.root i := by simp
  have pn (i : ι) : b.IsPos (-i) ↔ ¬b.IsPos i := RootPairing.Base.IsPos.neg_iff_not b i
  have shift : rhoShift b = inversionShift b := by
    funext w
    let e := P.weylGroupToPerm w
    have en (i : ι) : e.symm (-i) = -e.symm i := by
      apply e.injective
      apply P.root.injective
      rw [Equiv.apply_symm_apply, rn]
      change -P.root i = P.root (P.weylGroupToPerm w (-e.symm i))
      rw [← P.weylGroup_apply_root, rn, smul_neg, P.weylGroup_apply_root]
      exact congrArg (fun j => -P.root j) (e.apply_symm_apply i).symm
    let g (i : ι) := if b.IsPos (e.symm i) then P.root i else 0
    have perm : w • twoRho b = ∑ i, g i := by
      rw [← Equiv.sum_comp e g]
      unfold twoRho positive
      rw [Finset.smul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold g
      rw [Equiv.symm_apply_apply]
      split
      · exact P.weylGroup_apply_root w i
      · rfl
    have pair : ∑ i, g i = ∑ i ∈ positive b, (g i + g (-i)) := by
      rw [Finset.sum_add_distrib]
      unfold positive
      rw [Finset.sum_filter, Finset.sum_filter]
      have h := Equiv.sum_comp (Equiv.neg ι) (fun i => if b.IsPos i then g (-i) else 0)
      rw [← h, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change g i = _ + (if b.IsPos (-i) then g (- -i) else 0)
      rw [neg_neg]
      by_cases hi : b.IsPos i
      · rw [if_pos hi, if_neg (mt (pn i).mp (not_not.mpr hi)), add_zero]
      · rw [if_neg hi, if_pos ((pn i).mpr hi), zero_add]
    have eq : w • twoRho b = twoRho b + (inversionShift b w + inversionShift b w) := by
      rw [perm, pair]
      unfold twoRho inversionShift
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change g i + g (-i) = P.root i + (-(if ¬b.IsPos (e.symm i) then P.root i else 0) +
        -(if ¬b.IsPos (e.symm i) then P.root i else 0))
      unfold g
      rw [en, rn]
      by_cases h : b.IsPos (e.symm i)
      · rw [if_pos h, if_neg (mt (pn _).mp (not_not.mpr h)), if_neg (not_not.mpr h)]
        abel
      · rw [if_neg h, if_pos ((pn _).mpr h), if_pos h]
        abel
    funext j
    unfold rhoShift
    rw [eq, Pi.add_apply, Pi.add_apply]
    omega
  have hd : denominator b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    intro h
    have hn : -P.root i ≠ 0 := neg_ne_zero.mpr (fun hi => P.zero_notMem_range_root ⟨i, hi⟩)
    have hh := congrArg (fun a : GroupAlgebra n => a.coeff 0) h
    simp [monomial, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single, hn] at hh
  rw [shift] at hC
  rw [← hC, ← mul_assoc] at hW
  rw [mul_right_cancel₀ hd hW]
  simp [deformedFactor, specialize, monomial]
