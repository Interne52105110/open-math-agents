import OMAStatements.S_mo_476756
import Mathlib

/-!
If the determinant vanished there would be a nonzero vector c with zero combination of the
columns, so the polynomial sum of c j times the j-th product would have all coefficients zero
(its degree is at most n). Take the largest j with c j nonzero. If j is not 0, evaluating at the
element a given by the hypothesis kills all earlier products but not the j-th one, so c j = 0.
If j is 0, the coefficient of degree n gives c 0 = 0. Either way this is a contradiction.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  classical
  intro K _ n S hcard hS hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hmonic : ∀ j, (OMA.S_mo_476756.polynomial (S j)).Monic := fun j =>
    monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hdeg : ∀ j, (OMA.S_mo_476756.polynomial (S j)).natDegree = n := fun j =>
    (natDegree_finsetProd_X_sub_C_eq_card (S j) id).trans (hcard j)
  have heval : ∀ j (a : K), (OMA.S_mo_476756.polynomial (S j)).eval a = ∏ b ∈ S j, (a - b) := by
    intro j a
    unfold OMA.S_mo_476756.polynomial
    rw [eval_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [eval_sub, eval_X, eval_C]
  have hrow : ∀ i : Fin (n + 1), ∑ j, (OMA.S_mo_476756.polynomial (S j)).coeff i * c j = 0 :=
    fun i => congrFun hc i
  have hQ : ∑ j, C (c j) * OMA.S_mo_476756.polynomial (S j) = 0 := by
    ext k
    rw [finsetSum_coeff, coeff_zero]
    by_cases hk : k < n + 1
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hrow ⟨k, hk⟩)
      rw [coeff_C_mul, mul_comm]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hlt : (OMA.S_mo_476756.polynomial (S j)).natDegree < k := by
        rw [hdeg j]
        omega
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  obtain ⟨j1, hj1⟩ := Function.ne_iff.mp hc0
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => c j ≠ 0) id
    ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1⟩⟩
  have hc0' : c j0 ≠ 0 := (Finset.mem_filter.mp hj0).2
  have hgt : ∀ i, j0 < i → c i = 0 := by
    intro i hi
    by_contra hne
    have hle : i ≤ j0 := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact absurd hi (not_lt.mpr hle)
  by_cases hj00 : j0 = 0
  · subst hj00
    have h1 : (OMA.S_mo_476756.polynomial (S 0)).coeff n = 1 := by
      have h2 := (hmonic 0).coeff_natDegree
      rwa [hdeg 0] at h2
    have hs : ∑ j, (OMA.S_mo_476756.polynomial (S j)).coeff (Fin.last n) * c j
        = (OMA.S_mo_476756.polynomial (S 0)).coeff (Fin.last n) * c 0 :=
      Finset.sum_eq_single 0
        (fun i _ hi => by rw [hgt i (Fin.pos_iff_ne_zero.mpr hi), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)
    have h := hrow (Fin.last n)
    rw [hs, Fin.val_last, h1, one_mul] at h
    exact hc0' h
  · obtain ⟨a, ha, hlt⟩ := hS j0 hj00
    have he := congrArg (eval a) hQ
    rw [eval_finsetSum, eval_zero] at he
    have hs : ∑ j, eval a (C (c j) * OMA.S_mo_476756.polynomial (S j)) = eval a (C (c j0) * OMA.S_mo_476756.polynomial (S j0)) :=
      Finset.sum_eq_single j0
        (fun i _ hi => by
          rcases lt_or_gt_of_ne hi with h | h
          · rw [eval_mul, heval,
              Finset.prod_eq_zero (f := fun b => a - b) (hlt i h) (sub_self a), mul_zero]
          · rw [hgt i h, map_zero, zero_mul, eval_zero])
        (fun h => absurd (Finset.mem_univ _) h)
    rw [hs, eval_mul, eval_C, heval] at he
    rcases mul_eq_zero.mp he with h | h
    · exact hc0' h
    · exact (Finset.prod_ne_zero_iff.mpr fun b hb =>
        sub_ne_zero.mpr fun hab => ha (by rw [hab]; exact hb)) h
