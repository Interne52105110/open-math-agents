import OMAStatements.S_arxiv_2303_06462
import Mathlib

/-!
Contraction from the left and wedging from the right (and vice versa) in the exterior algebra.
We prove auxiliary commutation formulas (contraction of a product with a vector, involute and
contraction), then check every case of the boundary generators by hand.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_06462.main := by
  intro H _ a b
  have A : ∀ (e' : Module.Dual ℤ H) (v : H) (y : ExteriorAlgebra ℤ H),
      CliffordAlgebra.contractRight (ExteriorAlgebra.ι ℤ v * y) e' =
        ExteriorAlgebra.ι ℤ v * CliffordAlgebra.contractRight y e' +
          e' v • CliffordAlgebra.involute y := by
    intro e' v y
    induction y using CliffordAlgebra.right_induction with
    | algebraMap r =>
      rw [CliffordAlgebra.contractRight_mul_algebraMap, CliffordAlgebra.contractRight_ι,
        CliffordAlgebra.contractRight_algebraMap, mul_zero, zero_add, AlgHom.commutes,
        Algebra.smul_def]
    | add x y hx hy =>
      simp only [mul_add, map_add, LinearMap.add_apply, smul_add, hx, hy]
      abel
    | mul_ι m y hy =>
      rw [← mul_assoc, CliffordAlgebra.contractRight_mul_ι, CliffordAlgebra.contractRight_mul_ι,
        hy, map_mul CliffordAlgebra.involute, CliffordAlgebra.involute_ι]
      rw [add_mul, mul_sub, mul_smul_comm, mul_neg, smul_neg, smul_mul_assoc, ← mul_assoc]
      abel
  have B : ∀ (e : Module.Dual ℤ H) (y : ExteriorAlgebra ℤ H),
      CliffordAlgebra.contractLeft e (CliffordAlgebra.involute y) =
        -CliffordAlgebra.involute (CliffordAlgebra.contractLeft e y) := by
    intro e y
    induction y using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero, neg_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy, neg_add]
    | ι_mul y v hy =>
      rw [map_mul CliffordAlgebra.involute, CliffordAlgebra.involute_ι, neg_mul, map_neg,
        CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hy, map_sub,
        map_smul, map_mul CliffordAlgebra.involute, CliffordAlgebra.involute_ι, mul_neg, neg_mul]
  have C : ∀ (e e' : Module.Dual ℤ H) (x : ExteriorAlgebra ℤ H),
      CliffordAlgebra.contractLeft e (CliffordAlgebra.contractRight x e') =
        CliffordAlgebra.contractRight (CliffordAlgebra.contractLeft e x) e' := by
    intro e e' x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [CliffordAlgebra.contractRight_algebraMap, CliffordAlgebra.contractLeft_algebraMap,
        map_zero, LinearMap.zero_apply]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | ι_mul y v hy =>
      simp only [A, CliffordAlgebra.contractLeft_ι_mul, map_add, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, hy, B, smul_neg]
      abel
  have L1 : ∀ (e : Module.Dual ℤ H) (c : H), e c = 0 → ∀ x : ExteriorAlgebra ℤ H,
      CliffordAlgebra.contractLeft e (x * ExteriorAlgebra.ι ℤ c) =
        CliffordAlgebra.contractLeft e x * ExteriorAlgebra.ι ℤ c := by
    intro e c hec x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_ι, hec,
        map_zero, mul_zero, CliffordAlgebra.contractLeft_algebraMap, zero_mul]
    | add x y hx hy =>
      simp only [add_mul, map_add, hx, hy]
    | ι_mul y v hy =>
      rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hy,
        sub_mul, smul_mul_assoc, mul_assoc]
  refine ⟨?_, ?_⟩
  · intro x
    rcases a with e | c
    · exact ⟨CliffordAlgebra.contractLeft_contractLeft e x,
        CliffordAlgebra.contractRight_contractRight e x⟩
    · refine ⟨?_, ?_⟩
      · show ExteriorAlgebra.ι ℤ c * (ExteriorAlgebra.ι ℤ c * x) = 0
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · show x * ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ c = 0
        rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
  · intro hab x
    rcases a with e | c <;> rcases b with e' | c'
    · refine ⟨CliffordAlgebra.contractLeft_comm e e' x, CliffordAlgebra.contractRight_comm e' e x,
        ?_⟩
      exact C e e' x
    · have hec : e c' = 0 := hab
      refine ⟨?_, ?_, ?_⟩
      · show CliffordAlgebra.contractLeft e (ExteriorAlgebra.ι ℤ c' * x) =
          -(ExteriorAlgebra.ι ℤ c' * CliffordAlgebra.contractLeft e x)
        rw [CliffordAlgebra.contractLeft_ι_mul, hec, zero_smul, zero_sub]
      · show CliffordAlgebra.contractRight (x * ExteriorAlgebra.ι ℤ c') e =
          -(CliffordAlgebra.contractRight x e * ExteriorAlgebra.ι ℤ c')
        rw [CliffordAlgebra.contractRight_mul_ι, hec, zero_smul, zero_sub]
      · exact L1 e c' hec x
    · have hec : e' c = 0 := hab
      refine ⟨?_, ?_, ?_⟩
      · show ExteriorAlgebra.ι ℤ c * CliffordAlgebra.contractLeft e' x =
          -CliffordAlgebra.contractLeft e' (ExteriorAlgebra.ι ℤ c * x)
        rw [CliffordAlgebra.contractLeft_ι_mul, hec, zero_smul, zero_sub, neg_neg]
      · show CliffordAlgebra.contractRight x e' * ExteriorAlgebra.ι ℤ c =
          -CliffordAlgebra.contractRight (x * ExteriorAlgebra.ι ℤ c) e'
        rw [CliffordAlgebra.contractRight_mul_ι, hec, zero_smul, zero_sub, neg_neg]
      · show ExteriorAlgebra.ι ℤ c * CliffordAlgebra.contractRight x e' =
          CliffordAlgebra.contractRight (ExteriorAlgebra.ι ℤ c * x) e'
        rw [A, hec, zero_smul, add_zero]
    · have h2 : ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ c' =
          -(ExteriorAlgebra.ι ℤ c' * ExteriorAlgebra.ι ℤ c) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c c')
      refine ⟨?_, ?_, ?_⟩
      · show ExteriorAlgebra.ι ℤ c * (ExteriorAlgebra.ι ℤ c' * x) =
          -(ExteriorAlgebra.ι ℤ c' * (ExteriorAlgebra.ι ℤ c * x))
        rw [← mul_assoc (ExteriorAlgebra.ι ℤ c) (ExteriorAlgebra.ι ℤ c') x, h2, neg_mul, mul_assoc]
      · show x * ExteriorAlgebra.ι ℤ c' * ExteriorAlgebra.ι ℤ c =
          -(x * ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ c')
        rw [mul_assoc x (ExteriorAlgebra.ι ℤ c) (ExteriorAlgebra.ι ℤ c'), h2, mul_neg, neg_neg,
          ← mul_assoc]
      · exact (mul_assoc _ _ _).symm
