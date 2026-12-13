import OMAStatements.S_mo_219312
import Mathlib

/-!
The contraction is linear in its argument. Its matrix in the given basis is the product of the coefficient and Gram matrices.
-/

open OMA.S_mo_219312 in
theorem OMA.solution : type_of% @OMA.S_mo_219312.main := by
  intro k V ι _ _ _ _ _ b B G hg _ A
  let T : V →ₗ[k] V :=
    ∑ i, ∑ j, A i j • ((B (b j)).smulRight (b i))
  have ht (v : V) : contractRight B v (diagTensor b A) = T v := by
    simp [diagTensor, OMA.S_mo_219312.contractRight, T, LinearMap.sum_apply]
  have entry (l i : ι) : b.repr (T (b l)) i = (A * G) i l := by
    simp [T, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Matrix.mul_apply, hg]
  have criterion : (∀ v, T v = v) ↔ A * G = 1 := by
    constructor
    · intro h
      ext i l
      rw [← entry, h, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm (a := l)]
    · intro h
      have he : T = LinearMap.id := by
        apply b.ext
        intro l
        apply b.repr.injective
        ext i
        rw [entry, h, LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply,
          Matrix.one_apply]
        simp only [eq_comm (a := l)]
      rw [he]
      exact fun _ => rfl
  simp_rw [ht, criterion]
  constructor
  · intro h
    calc
      A = A * (G * ⅟G) := by rw [mul_invOf_self, mul_one]
      _ = ⅟G := by rw [← mul_assoc, h, one_mul]
  · rintro rfl
    exact invOf_mul_self G
