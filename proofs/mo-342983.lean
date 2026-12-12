import OMAStatements.S_mo_342983
import Mathlib

/-!
Normalize each factor of the general linear group order and reverse
the indices. Split off the first normalized factor and shift the
remaining product to compare consecutive dimensions.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  let q : ℚ := Fintype.card F
  have qp : 0 < q := by unfold q; positivity
  have q0 := qp.ne'
  let P (i : ℕ) := 1 - q ^ (-(i : ℤ))
  let G (m : ℕ) : ℚ := Nat.card (Matrix.GeneralLinearGroup (Fin m) F)
  have norm (m : ℕ) : G m / q ^ (m^2) = ∏ i ∈ Icc 1 m, P i := by
    unfold G
    rw [Matrix.card_GL_field, Nat.cast_prod]
    have den : q ^ (m^2) = ∏ _ : Fin m, q ^ m := by
      rw [prod_const, card_univ, Fintype.card_fin, sq, pow_mul]
    rw [den, ← prod_div_distrib]
    refine prod_bij (fun i _ => m-i.val) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_Icc]
      omega
    · intro i _ j _ e
      apply Fin.ext
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨⟨m-j, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      have h : Fintype.card F ^ i.val ≤ Fintype.card F ^ m :=
        Nat.pow_le_pow_right Fintype.card_pos i.isLt.le
      rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_pow]
      change (q^m - q^i.val) / q^m = 1 - q ^ (-((m-i.val : ℕ) : ℤ))
      rw [sub_div, div_self (pow_ne_zero _ q0), Nat.cast_sub i.isLt.le, neg_sub,
        zpow_sub₀ q0, zpow_natCast, zpow_natCast]
  refine ⟨fun m => Matrix.card_GL_field m, norm, ?_⟩
  intro n hn
  have shift : (∏ i ∈ Icc 2 n, (1 - q ^ (1 - (i : ℤ)))) = ∏ i ∈ Icc 1 (n-1), P i := by
    refine prod_bij (fun i _ => i-1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      rw [mem_Icc] at hi hj
      omega
    · intro j hj
      rw [mem_Icc] at hj
      exact ⟨j+1, by rw [mem_Icc]; omega, by omega⟩
    · intro i hi
      rw [mem_Icc] at hi
      unfold P
      rw [show 1 - (i : ℤ) = -((i-1 : ℕ) : ℤ) by omega]
  have split : (∏ i ∈ Icc 1 n, P i) = (q-1)/q * ∏ i ∈ Icc 2 n, P i := by
    rw [show Icc 1 n = insert 1 (Icc 2 n) by ext i; simp only [mem_insert, mem_Icc]; omega,
      prod_insert (by simp : 1 ∉ Icc 2 n)]
    have e : P 1 = (q-1)/q := by
      unfold P
      rw [sub_div, div_self q0, one_div, Nat.cast_one, zpow_neg, zpow_one]
    rw [e]
  have gn := (div_eq_iff (pow_ne_zero _ q0)).mp (norm n)
  have gm := (div_eq_iff (pow_ne_zero _ q0)).mp (norm (n-1))
  rw [split] at gn
  change q ^ (1 - (n : ℤ)^2) / (q-1) *
    (∏ i ∈ Icc 2 n, (P i * (1 - q ^ (1 - (i : ℤ))))⁻¹) =
    q ^ ((n-1)^2) / (G (n-1) * G n)
  rw [prod_inv_distrib, prod_mul_distrib, shift, gn, gm, zpow_sub₀ q0, zpow_one,
    ← Nat.cast_pow, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hc := mul_inv_cancel₀ (pow_ne_zero ((n-1)^2) q0)
  linear_combination -q * (q-1)⁻¹ * (q^(n^2))⁻¹ * (∏ i ∈ Icc 2 n, P i)⁻¹ *
    (∏ i ∈ Icc 1 (n-1), P i)⁻¹ * hc
