import OMAStatements.S_mo_434419
import Mathlib

/-!
Distribute over the two finite supports and reduce to single terms.
Associativity follows by expanding the determinant cocycle in the exponent.
-/

open OMA.S_mo_434419 in
theorem OMA.solution : type_of% @OMA.S_mo_434419.main := by
  intro m
  let M := ksMul m
  let T := (ℕ × ℕ) →₀ ℚ
  have L (f g h : T) : M (f+g) h = M f h + M g h := by
    unfold M ksMul
    apply Finsupp.sum_add_index'
    · intro a
      simp
    · intro a b c
      simp [Finsupp.sum, mul_add, add_mul, Finsupp.single_add, Finset.sum_add_distrib]
  have R (f g h : T) : M f (g+h) = M f g + M f h := by
    unfold M ksMul
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finsupp.sum_add_index' (f := g) (g := h) (h := fun v d =>
      Finsupp.single (a.1+v.1,a.2+v.2)
        ((-1 : ℚ) ^ (m * ((a.1 : ℤ)*v.2 - (a.2 : ℤ)*v.1)) * f a * d))
    · intro b
      simp
    · intro b c d
      simp [mul_add, Finsupp.single_add]
  have Z (f : T) : M 0 f = 0 ∧ M f 0 = 0 := by simp [M, ksMul]
  have S (u v : ℕ × ℕ) (c d : ℚ) :
      M (Finsupp.single u c) (Finsupp.single v d) =
      Finsupp.single (u.1+v.1,u.2+v.2)
        ((-1 : ℚ) ^ (m * ((u.1 : ℤ)*v.2 - (u.2 : ℤ)*v.1)) * c * d) := by
    unfold M ksMul
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · simp
    · simp
  refine ⟨?_, ?_, ?_, L, R, ?_⟩
  · intro a b c d
    rw [← show M = ksMul m from rfl, S, Finsupp.smul_single]
    simp
  · intro f
    change M ksOne f = f ∧ M f ksOne = f
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨(Z _).2, (Z _).1⟩
    | add f g hf hg => rw [R, L, hf.1, hf.2, hg.1, hg.2]; exact ⟨rfl, rfl⟩
    | single a b => simp [ksOne, S]
  · intro f g h
    change M (M f g) h = M f (M g h)
    induction f using Finsupp.induction_linear with
    | zero => rw [(Z _).1, (Z _).1, (Z _).1]
    | add f f' ih ih' => rw [L, L, L, ih, ih']
    | single u c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [(Z _).2, (Z _).1, (Z _).2]
      | add g g' ih ih' => rw [R, L, L, R, ih, ih']
      | single v d =>
        induction h using Finsupp.induction_linear with
        | zero => rw [(Z _).2, (Z _).2, (Z _).2]
        | add h h' ih ih' => rw [R, R, R, ih, ih']
        | single w e =>
          rw [S, S, S, S]
          simp only [add_assoc, Nat.cast_add]
          congr 1
          have coc (a b p q : ℤ) (he : a+b=p+q) :
              (-1 : ℚ)^a * ((-1 : ℚ)^b * c * d) * e =
              (-1 : ℚ)^p * c * ((-1 : ℚ)^q * d * e) := by
            have eq : (-1 : ℚ)^a * (-1 : ℚ)^b = (-1 : ℚ)^p * (-1 : ℚ)^q := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), he, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
            linear_combination c*d*e*eq
          apply coc
          ring
  · intro r f g
    change M (r • f) g = r • M f g ∧ M f (r • g) = r • M f g
    induction f using Finsupp.induction_linear with
    | zero => simp only [smul_zero, (Z _).1, and_self]
    | add f f' ih ih' =>
      simp only [smul_add, L, ih.1, ih.2, ih'.1, ih'.2, and_self]
    | single u c =>
      induction g using Finsupp.induction_linear with
      | zero => simp only [smul_zero, (Z _).2, and_self]
      | add g g' ih ih' =>
        simp only [smul_add, R, ih.1, ih.2, ih'.1, ih'.2, and_self]
      | single v d =>
        simp only [Finsupp.smul_single, S, smul_eq_mul]
        constructor <;> congr 1 <;> ring
