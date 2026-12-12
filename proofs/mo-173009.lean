import OMAStatements.S_mo_173009
import Mathlib

/-!
All parts are direct computations: the Kronecker determinant formula
`det (A ⊗ B) = det A ^ r * det B ^ n`, multiplicativity of `zpow`, and, for odd `m`,
the reversal `i ↦ m - i` flips the sign `(-1)^i`, so the alternating products and sums
are equal to their own inverses / negatives.
-/

open OMA.S_mo_173009 in
theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  have hk : ∀ {K : Type} [Field K] {n r : ℕ} (A : Matrix (Fin n) (Fin n) K)
      (B : Matrix (Fin r) (Fin r) K),
      (Matrix.kroneckerMap (· * ·) A B).det = A.det ^ r * B.det ^ n := by
    intro K _ n r A B
    have h := Matrix.det_kronecker A B
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  have hpow : ∀ {K : Type} [Field K] (a : K) (n : ℕ) (e : ℤ), (a ^ n) ^ e = (a ^ e) ^ n := by
    intro K _ a n e
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hfac : ∀ {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
      (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
      (N : Fin (m + 1) → Matrix (Fin r) (Fin r) K),
      twistedComplexDet (fun i => Matrix.kroneckerMap (· * ·) (D i) (N i)) =
        complexDet D ^ r * ∏ i : Fin (m + 1), (N i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
    intro K _ m r c D N
    unfold twistedComplexDet complexDet
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hk, mul_zpow, hpow, hpow, zpow_mul, zpow_natCast]
  have key : ∀ j k : ℕ, (-1 : ℤ) ^ j * (-1) = (-1) ^ (j + k + 1) * (-1) ^ k := by
    intro j k
    rw [pow_add, pow_add, pow_one]
    have h2 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℤ) ^ j * h2
  have h4a : ∀ (m : ℕ) (i : Fin (m + 1)),
      (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) =
        (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) := by
    intro m i
    have hi := i.isLt
    have h := key i (m - i)
    rw [show (i : ℕ) + (m - i) + 1 = m + 1 by omega] at h
    rw [Fin.val_rev, show m + 1 - ((i : ℕ) + 1) = m - i by omega]
    exact h
  have hrev : ∀ (m : ℕ), m % 2 = 1 → ∀ i : Fin (m + 1),
      (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) = -(-1 : ℤ) ^ (i : ℕ) := by
    intro m hm i
    have hm1 : (-1 : ℤ) ^ (m + 1) = 1 := Even.neg_one_pow ⟨(m + 1) / 2, by omega⟩
    have h := h4a m i
    rw [hm1, one_mul] at h
    rw [← h]
    ring
  refine ⟨?_, ?_, ?_, h4a, ?_, ?_, ?_⟩
  · intro K _ m c
    refine ⟨?_, ?_, ?_⟩
    · unfold complexDet
      simp
    · intro A B
      unfold complexDet
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Matrix.det_mul, mul_zpow]
    · intro D
      unfold complexDet
      simp only [Matrix.det_transpose]
  · intro K _ m r c D M
    have h1 : twistedComplexDet (twistByLocalSystem D M) = _ := hfac c D M
    refine ⟨h1, fun hr => ?_⟩
    have h2 : twistedComplexDet (twistByDetBundle D M) = _ :=
      hfac c D (fun i => fun _ _ => (M i).det)
    rw [h1, h2, pow_one, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Matrix.det_unique (fun _ _ => (M i).det : Matrix (Fin 1) (Fin 1) K)]
  · intro K _ m r c D M₀ h0
    have h1 : twistedComplexDet (twistByLocalSystem D (fun _ => M₀)) = _ :=
      hfac c D (fun _ => M₀)
    rw [h1]
    congr 1
    unfold complexEulerChar
    have hs : ∀ s : Finset (Fin (m + 1)),
        ∏ i ∈ s, M₀.det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) =
          M₀.det ^ (∑ i ∈ s, (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ h0]
    exact hs Finset.univ
  · intro m c hm hc
    have h1 : complexEulerChar c = -complexEulerChar c := by
      unfold complexEulerChar
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by
        simp only [Fin.revPerm_apply]
        rw [hrev m hm i, hc]
        ring)
    linarith
  · intro K _ m c D hm hD0 hD
    have hx : complexDet D ≠ 0 := by
      unfold complexDet
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hD0 i))
    have hD' : ∀ i, (D (Fin.revPerm i)).det = (D i).det := hD
    have h1 : complexDet D = (complexDet D)⁻¹ := by
      unfold complexDet
      rw [← Finset.prod_inv_distrib]
      exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by
        simp only [Fin.revPerm_apply]
        rw [hrev m hm i, hD', zpow_neg, inv_inv])
    rw [sq]
    calc complexDet D * complexDet D = complexDet D * (complexDet D)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hx
  · intro K _ m c D hm hD0 hD
    have hx : complexDet D ≠ 0 := by
      unfold complexDet
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hD0 i))
    have hD' : ∀ i, (D (Fin.revPerm i)).det ^ 2 = (D i).det ^ 2 := hD
    have h1 : complexDet D ^ 2 = (complexDet D ^ 2)⁻¹ := by
      unfold complexDet
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
      exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by
        simp only [Fin.revPerm_apply]
        rw [hrev m hm i, zpow_neg, inv_pow, inv_inv, ← hpow, ← hpow, hD'])
    calc complexDet D ^ 4 = complexDet D ^ 2 * complexDet D ^ 2 := by ring
      _ = complexDet D ^ 2 * (complexDet D ^ 2)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hx)
