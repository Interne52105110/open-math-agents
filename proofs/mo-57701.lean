import OMAStatements.S_mo_57701
import Mathlib

/-!
Degree-one generators anticommute (`ExteriorAlgebra.ι_add_mul_swap`). Moving one generator past a
product of `n` generators costs `(-1)^n`, by induction on the list; graded commutativity follows by
a second induction on the first list.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57701.main := by
  intro R M _ _ _
  have h1 : ∀ x y : M, ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := fun x y =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hA : ∀ (x : M) (ys : List M), ExteriorAlgebra.ι R x * (ys.map (ExteriorAlgebra.ι R)).prod =
      (-1 : R) ^ ys.length • ((ys.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R x) := by
    intro x ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.prod_cons]
      calc ExteriorAlgebra.ι R x * (ExteriorAlgebra.ι R y * (ys.map (ExteriorAlgebra.ι R)).prod)
          = -(ExteriorAlgebra.ι R y * (ExteriorAlgebra.ι R x * (ys.map (ExteriorAlgebra.ι R)).prod)) := by
            rw [← mul_assoc, ← mul_assoc, h1 x y, neg_mul]
        _ = -(ExteriorAlgebra.ι R y * ((-1 : R) ^ ys.length •
              ((ys.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R x))) := by rw [ih]
        _ = (-1 : R) ^ (ys.length + 1) • (ExteriorAlgebra.ι R y * (ys.map (ExteriorAlgebra.ι R)).prod *
              ExteriorAlgebra.ι R x) := by
            rw [mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]
  refine ⟨h1, ?_⟩
  intro xs ys
  unfold OMA.S_mo_57701.wedgeList
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    calc ExteriorAlgebra.ι R x * (xs.map (ExteriorAlgebra.ι R)).prod * (ys.map (ExteriorAlgebra.ι R)).prod
        = ExteriorAlgebra.ι R x * ((xs.map (ExteriorAlgebra.ι R)).prod *
            (ys.map (ExteriorAlgebra.ι R)).prod) := mul_assoc _ _ _
      _ = ExteriorAlgebra.ι R x * ((-1 : R) ^ (xs.length * ys.length) •
            ((ys.map (ExteriorAlgebra.ι R)).prod * (xs.map (ExteriorAlgebra.ι R)).prod)) := by rw [ih]
      _ = (-1 : R) ^ (xs.length * ys.length) • (ExteriorAlgebra.ι R x *
            (ys.map (ExteriorAlgebra.ι R)).prod * (xs.map (ExteriorAlgebra.ι R)).prod) := by
          rw [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (xs.length * ys.length) • (((-1 : R) ^ ys.length •
            ((ys.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R x)) *
            (xs.map (ExteriorAlgebra.ι R)).prod) := by rw [hA]
      _ = (-1 : R) ^ ((xs.length + 1) * ys.length) • ((ys.map (ExteriorAlgebra.ι R)).prod *
            (ExteriorAlgebra.ι R x * (xs.map (ExteriorAlgebra.ι R)).prod)) := by
          rw [smul_mul_assoc, smul_smul, ← pow_add, mul_assoc, add_mul, one_mul]
