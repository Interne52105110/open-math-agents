import OMAStatements.S_mo_293640
import Mathlib

/-!
Over the finite group S3, the contraction is `h ↦ ∑ x, f x * a (x * h)`; the coefficient of a
product is a double sum, so (1) follows by swapping finite sums and associativity.
For (2) take f, g the basis vectors of two non-commuting transpositions and `a` the
indicator of their product.
-/

open scoped MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  have hc : ∀ (F : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) (a : Equiv.Perm (Fin 3) → ℚ) (h),
      OMA.S_mo_293640.contraction F a h = ∑ x, F.coeff x * a (x * h) := by
    intro F a h
    unfold OMA.S_mo_293640.contraction
    rw [Finsupp.sum_fintype]
    intro i
    exact zero_mul _
  have hm : ∀ (F G : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) (z : Equiv.Perm (Fin 3)),
      (F * G).coeff z = ∑ x, ∑ y, if x * y = z then F.coeff x * G.coeff y else 0 := by
    intro F G z
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finsupp.sum_fintype]
      intro i
      simp
    · intro i
      simp
  have hs : ∀ (x : Equiv.Perm (Fin 3)) (c : ℚ) (a : Equiv.Perm (Fin 3) → ℚ) (h),
      OMA.S_mo_293640.contraction (MonoidAlgebra.single x c) a h = c * a (x * h) := by
    intro x c a h
    unfold OMA.S_mo_293640.contraction
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
  refine ⟨fun f g a => ?_, ?_⟩
  · funext h
    rw [hc, hc]
    simp_rw [hc, hm]
    calc ∑ z, (∑ x, ∑ y, if x * y = z then f.coeff x * g.coeff y else 0) * a (z * h)
        = ∑ z, ∑ x, ∑ y, if x * y = z then f.coeff x * g.coeff y * a (z * h) else 0 := by
          simp only [Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ x, ∑ y, ∑ z, if x * y = z then f.coeff x * g.coeff y * a (z * h) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, f.coeff x * g.coeff y * a (x * y * h) := by
          simp
      _ = ∑ y, ∑ x, f.coeff x * g.coeff y * a (x * y * h) := Finset.sum_comm
      _ = ∑ y, g.coeff y * ∑ x, f.coeff x * a (x * (y * h)) := by
          simp only [Finset.mul_sum, mul_assoc]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  · have hne : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by
      decide
    refine ⟨MonoidAlgebra.single (Equiv.swap 0 1) 1, MonoidAlgebra.single (Equiv.swap 1 2) 1,
      fun x => if x = Equiv.swap 0 1 * Equiv.swap 1 2 then 1 else 0, ?_⟩
    intro heq
    have := congrFun heq 1
    simp [MonoidAlgebra.single_mul_single, hs, hne] at this
