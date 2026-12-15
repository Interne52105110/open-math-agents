import OMAStatements.S_mo_394542
import Mathlib

/-!
Separate the mutated factor from the two exchange monomials.
For the Casimir identities collect exponents by columns and use the null relation.
-/

open OMA.S_mo_394542 in
theorem OMA.solution : type_of% @OMA.S_mo_394542.main := by
  have posneg (z : ℤ) : intPos z - intNeg z = z := by
    unfold intPos intNeg
    split_ifs <;> omega
  have flip (z : ℤ) : intPos (-z) = intNeg z := by simp [intPos, intNeg]
  have flip' (z : ℤ) : intNeg (-z) = intPos z := by simp [intPos, intNeg]
  have power {n : ℕ} {K : Type} [Field K] (x : K) (hx : x ≠ 0) (e : Fin n → ℤ) :
      ∏ i, x ^ e i = x ^ (∑ i, e i) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
  have exchange {n : ℕ} {K : Type} [Field K] (B : Fin n → Fin n → ℤ)
      (k : Fin n) (l : Fin n → K) (hl : ∀ i, l i ≠ 0) :
      ensembleMap B l k = (∏ j, l j ^ intPos (B k j)) / (∏ j, l j ^ intNeg (B k j)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_sub₀ (hl j), posneg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n B k h
    constructor
    · intro i j
      unfold mutMat
      rw [h i j, h k j, h i k, flip, flip, flip', flip']
      split
      next hji => rw [if_pos (Or.symm hji)]
      next hji =>
        rw [if_neg (fun hij => hji (Or.symm hij))]
        ring
    · funext i j
      simp only [mutMat, or_true, true_or, ↓reduceIte, flip, flip']
      split <;> ring
  · intro n K _ B k l h hl
    have hkk : B k k = 0 := by have := h k k; omega
    let P := ∏ j, l j ^ intPos (B k j)
    let N := ∏ j, l j ^ intNeg (B k j)
    have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hl i)
    have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hl i)
    have hx : ensembleMap B l k = P / N := exchange B k l hl
    funext i
    by_cases hi : i = k
    · subst i
      simp only [mutX, ↓reduceIte, ensembleMap, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = k
      · simp [hj, mutMat, hkk]
      · simp [mutMat, mutA, hj]
    let b := B i k
    have row (f : ℤ → ℤ) (hf : f 0 = 0)
        (he : ∀ j, j ≠ k → mutMat B k i j = B i j + f (B k j) * b) :
        ensembleMap (mutMat B k) (mutA B k l) i =
          ensembleMap B l i * (P + N) ^ (-b) * (∏ j, l j ^ f (B k j)) ^ b := by
      unfold ensembleMap
      rw [← Finset.prod_zpow]
      have single : (P + N) ^ (-b) = ∏ j : Fin n, if j = k then (P + N) ^ (-b) else 1 := by simp
      rw [single, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j
        rw [hkk, hf, zpow_zero, one_zpow, mul_one, if_pos rfl]
        simp only [mutA, mutMat, or_true, ↓reduceIte]
        change ((P + N) / l k) ^ (-b) = l k ^ b * _
        rw [div_zpow, zpow_neg (l k), div_inv_eq_mul, mul_comm]
      · rw [he j hj, zpow_add₀ (by simp [mutA, hj, hl]), if_neg hj, mul_one,
            zpow_mul]
        simp [mutA, hj]
    rw [mutX, if_neg hi, hx]
    split
    next hb =>
      rw [row intPos (by decide) (by
        intro j hj
        simp [mutMat, hi, hj, intPos, intNeg, hb, not_lt.mpr hb.le, b, mul_comm])]
      rw [inv_div, show 1 + N / P = (P + N) / P by field_simp, div_zpow, zpow_neg P,
          div_inv_eq_mul, mul_assoc]
    next hb =>
      rw [row intNeg (by decide) (by
        intro j hj
        simp only [mutMat, hi, hj, or_self, ↓reduceIte, b]
        rw [show intPos (B i k) = 0 from if_neg hb,
            show intNeg (B i k) = -B i k by unfold intNeg; split <;> omega]
        ring)]
      rw [show 1 + P / N = (P + N) / N by field_simp; ring, div_zpow, zpow_neg N,
          div_inv_eq_mul, mul_assoc]
  · intro n K _ B v l hv hl
    simp only [ensembleMap, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro j _
    simp_rw [show ∀ i, B i j * v i = v i * B i j from fun i => mul_comm _ _]
    rw [power _ (hl j), hv, zpow_zero]
  · intro n K _ B k v x h hv hx hs
    have hkk : B k k = 0 := by have := h k k; omega
    let s := ∑ i, v i * intPos (B i k)
    have pk : intPos 0 = 0 := by decide
    constructor
    · intro j
      by_cases hj : j = k
      · subst j
        rw [← neg_zero, ← hv k, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = k <;> simp [mutCasimir, mutMat, hi, hkk]
      have eqn (i : Fin n) :
          mutCasimir B k v i * mutMat B k i j =
          v i * B i j + v i * intPos (B i k) * B k j +
          v i * B i k * intNeg (B k j) - (if i = k then s * B k j else 0) := by
        by_cases hi : i = k
        · subst i
          simp only [mutCasimir, mutMat, true_or, ↓reduceIte, pk, hkk, s]
          ring
        simp only [mutCasimir, mutMat, hi, hj, or_self, ↓reduceIte]
        linear_combination
          v i * intPos (B i k) * posneg (B k j) +
          v i * intNeg (B k j) * posneg (B i k)
      simp_rw [eqn]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, hv, hv]
      simp [s]
    · have eqn (i : Fin n) :
          mutX B k x i ^ mutCasimir B k v i =
          x i ^ v i * x k ^ (v i * intPos (B i k)) *
          (1 + x k) ^ (-(v i * B i k)) * (if i = k then x k ^ (-s) else 1) := by
        by_cases hi : i = k
        · subst i
          simp only [mutX, mutCasimir, ↓reduceIte, pk, hkk, mul_zero, neg_zero,
            zpow_zero, mul_one, inv_zpow, ← zpow_neg, ← zpow_add₀ (hx k), s]
          congr 1
          ring
        rw [mutX, if_neg hi, mutCasimir, if_neg hi, if_neg hi, mul_one]
        split
        next hb =>
          rw [show 1 + (x k)⁻¹ = (1 + x k) / x k by rw [add_div, div_self (hx k), one_div, add_comm],
            mul_zpow, ← zpow_mul, div_zpow, div_eq_mul_inv, ← zpow_neg, intPos, if_pos hb,
            show -B i k * v i = -(v i * B i k) by ring, neg_neg]
          ring
        next hb =>
          rw [intPos, if_neg hb, mul_zero, zpow_zero, mul_one, mul_zpow, ← zpow_mul,
            show -B i k * v i = -(v i * B i k) by ring]
      simp_rw [eqn]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        power _ (hx k), power _ hs, Finset.sum_neg_distrib, hv]
      have single : (∏ i : Fin n, if i = k then x k ^ (-s) else 1) = x k ^ (-s) := by simp
      rw [single, neg_zero, zpow_zero, mul_one,
          mul_assoc, ← zpow_add₀ (hx k), show (∑ i, v i * intPos (B i k)) + -s = 0 from add_neg_cancel s,
          zpow_zero, mul_one]
  · intro n K _ B u t l hu ht
    funext i
    simp only [ensembleMap, mul_zpow, Finset.prod_mul_distrib, ← zpow_mul]
    simp_rw [show ∀ j, u j * B i j = B i j * u j from fun j => mul_comm _ _]
    rw [power t ht, hu, zpow_zero, one_mul]
