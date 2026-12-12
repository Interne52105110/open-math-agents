import OMAStatements.S_mo_412576
import Mathlib

/-!
Factor the two character sums into coordinate products. The resulting
pointwise identity gives inversion, and expanding one coefficient gives Parseval.
-/

open OMA.S_mo_412576 in
theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hk (x y : Fin n → Bool) :
      (∑ S : Finset (Fin n), walshChar S x * walshChar S y) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    simp only [walshChar, ← Finset.prod_mul_distrib]
    rw [show (Finset.univ : Finset (Finset (Fin n))) = Finset.univ.powerset by ext; simp,
      ← Finset.prod_one_add]
    split
    · subst y
      have he (i : Fin n) : (1 : ℝ) + (if x i then -1 else 1) * (if x i then -1 else 1) = 2 := by
        cases x i <;> norm_num
      simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rename_i h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  have hi (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
      f x = ∑ S, fourierCoeff f S * walshChar S x := by
    simp only [OMA.S_mo_412576.fourierCoeff, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, hk]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    field_simp
  refine ⟨?_, hi, ?_⟩
  · intro S T
    let b (U : Finset (Fin n)) (i : Fin n) (z : Bool) : ℝ :=
      if i ∈ U then (if z then -1 else 1) else 1
    have he (U : Finset (Fin n)) (x : Fin n → Bool) :
        walshChar U x = ∏ i, b U i (x i) := by
      simp [b, ← Finset.prod_filter, walshChar]
    simp only [he, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i z => b S i z * b T i z)]
    split
    · subst T
      have hh (i : Fin n) : (∑ z, b S i z * b S i z) = 2 := by
        by_cases h : i ∈ S <;> norm_num [b, h, Fintype.sum_bool]
      simp only [hh, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hn]
    · rename_i h
      obtain ⟨i, hi'⟩ := not_forall.mp (mt Finset.ext h)
      apply mul_eq_zero.mpr
      right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
        simp [b, hs, ht] at hi' ⊢
  · intro f
    calc
      _ = ∑ S, fourierCoeff f S * ((2 : ℝ) ^ n)⁻¹ *
            ∑ x, f x * walshChar S x := by
        apply Finset.sum_congr rfl
        intro S _
        rw [mul_assoc]
        exact sq _
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [sq, show f x * f x = f x * (∑ S, fourierCoeff f S * walshChar S x) from
          congrArg (f x * ·) (hi f x), Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
