import OMAStatements.S_mo_249511
import Mathlib

/-!
Pair the summand with its transpose. Clifford anticommutation gives
the two curvature terms off the diagonal, while the diagonal gives the
negative squares. The scalar identities use the square of the imaginary unit.
-/

open OMA.S_mo_249511 in
theorem OMA.solution : type_of% @OMA.S_mo_249511.main := by
  constructor
  · intro A _ _ n c a b hc hd ha hb hab
    let x (i : Fin n) := a i + b i
    let t (i j : Fin n) := c i * x i * (c j * x j)
    let d (i : Fin n) := -(a i * a i) + -(b i * b i) - (2 : ℝ) • (a i * b i)
    have h (i j : Fin n) :
        (1 / 2 : ℝ) • (t i j + t j i) =
          (if j = i then d i else 0) +
          (1 / 2 : ℝ) • (c i * c j * OMA.S_mo_249511.comm (a i) (a j)) +
          (1 / 2 : ℝ) • (c i * c j * OMA.S_mo_249511.comm (b i) (b j)) := by
      have ht (k l : Fin n) : t k l = c k * c l * (x k * x l) := by
        have hx : c l * x k = x k * c l := by
          unfold x
          rw [mul_add, ha, hb, add_mul]
        unfold t
        rw [← mul_assoc, mul_assoc (c k) (x k), ← hx, ← mul_assoc, mul_assoc]
      rw [ht, ht]
      by_cases e : j = i
      · subst j
        rw [smul_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul, hc]
        simp only [if_true, OMA.S_mo_249511.comm, sub_self, mul_zero, smul_zero, add_zero]
        simp only [d, x,
          neg_mul, one_mul, add_mul, mul_add, hab, two_smul ℝ]
        abel
      · rw [if_neg e, zero_add, ← smul_add, hd j i e, neg_mul, ← sub_eq_add_neg,
          ← mul_sub, ← mul_add]
        congr 2
        unfold x OMA.S_mo_249511.comm
        simp only [add_mul, mul_add, hab]
        abel
    change (∑ i, c i * x i) * (∑ i, c i * x i) = _
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    change (∑ i, ∑ j, t i j) = _
    calc
      _ = ∑ i, ∑ j, (1 / 2 : ℝ) • (t i j + t j i) := by
        simp only [← Finset.smul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => t j i), smul_add, ← add_smul,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      _ = _ := by
        simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          d, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  · intro a b ha _
    dsimp only
    have e : (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha
    have h₁ : -(1 / 2 : ℂ) * (a * Complex.I * (a * Complex.I)) = ((2 : ℝ) : ℂ) / 4 := by
      push_cast
      rw [← sq, mul_pow, e, Complex.I_sq]
      ring
    have h₂ : (a : ℂ) * Complex.I * (-(1 / 2 : ℂ) * (b * Complex.I)) = (a : ℂ) * b / 2 := by
      linear_combination -(a : ℂ) * b / 2 * Complex.I_sq
    refine ⟨h₁, h₂, ?_⟩
    rw [h₁, h₂]
    rintro ⟨rfl, rfl⟩
    norm_num
