import OMAStatements.S_mo_69591
import Mathlib

/-!
Expanding the determinant of I + A uses the traces of A and its adjugate.
The involution (I - A)(I + A)⁻¹ exchanges rotations off the cut with
skew matrices, which are parametrized by their upper triangles.
-/

open Matrix OMA.S_mo_69591 in
theorem OMA.solution : type_of% @OMA.S_mo_69591.main := by
  let M := Matrix (Fin 3) (Fin 3) ℝ
  let G := specialOrthogonalGroup (Fin 3) ℝ
  have detEq (A : G) : (1 + A.val).det = 2 * (1 + A.val.trace) := by
    obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp A.property
    have ht := (mem_orthogonalGroup_iff _ _).mp ho
    have ha : A.val.adjugate = A.valᵀ := by
      calc
        _ = A.val.adjugate * (A.val * A.valᵀ) := by rw [ht, mul_one]
        _ = _ := by rw [← mul_assoc, adjugate_mul, hd, one_smul, one_mul]
    have he (B : Matrix (Fin 3) (Fin 3) ℝ) : (1 + B).det = 1 + B.trace + B.adjugate.trace + B.det := by
      simp [det_fin_three, trace, Fin.sum_univ_succ, adjugate_fin_three]
      ring
    rw [he, ha, trace_transpose, hd]
    ring
  have cut (A : G) : A ∈ branchCut ↔ (1 + A.val).det = 0 := by
    change A.val.trace = -1 ↔ _
    rw [detEq]
    constructor <;> intro h <;> linarith
  refine ⟨isClosed_eq (continuous_subtype_val.matrix_trace) continuous_const, ?_, ?_⟩
  · intro A
    rw [cut, ← exists_mulVec_eq_zero_iff]
    simp only [add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg']
  let C := fun A : M => (1 - A) * (1 + A)⁻¹
  have cancel (A X Y : M) (h : IsUnit A.det) (e : X * A = Y * A) : X = Y := by
    rw [← A.mul_nonsing_inv_cancel_right X h, e, A.mul_nonsing_inv_cancel_right Y h]
  have sand (A X Y : M) (h : IsUnit A.det)
      (e : Aᵀ * X * A = Aᵀ * Y * A) : X = Y := by
    have t := congrArg Matrix.transpose (cancel A _ _ h e)
    rw [transpose_mul, transpose_mul, transpose_transpose] at t
    exact Matrix.transpose_injective (cancel A _ _ h t)
  have eqC (A : M) (h : IsUnit (1 + A).det) : C A * (1 + A) = 1 - A :=
    nonsing_inv_mul_cancel_right _ _ h
  have plus (A : M) (h : IsUnit (1 + A).det) : (1 + C A) * (1 + A) = 1 + 1 := by
    rw [add_mul, one_mul, eqC A h]
    abel
  have unitC (A : M) (h : IsUnit (1 + A).det) : IsUnit (1 + C A).det := by
    have e := congrArg Matrix.det (plus A h)
    rw [det_mul] at e
    have hn : ((1 : Matrix (Fin 3) (Fin 3) ℝ) + 1).det ≠ 0 := by
      rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from (two_smul ℝ _).symm, det_smul, det_one]
      norm_num
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (e ▸ hn : (1 + C A).det * (1 + A).det ≠ 0))
  have invC (A : M) (h : IsUnit (1 + A).det) : C (C A) = A := by
    apply cancel _ _ _ (unitC A h)
    rw [eqC _ (unitC A h)]
    apply cancel _ _ _ h
    rw [sub_mul, one_mul, eqC A h, mul_assoc, plus A h]
    noncomm_ring
  have skew (A : G) (h : IsUnit (1 + A.val).det) : (C A.val)ᵀ = -C A.val := by
    have ho := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp A.property).1
    apply sand _ _ _ h
    rw [← transpose_mul, eqC _ h, mul_neg, neg_mul, mul_assoc (1 + A.val)ᵀ,
      eqC _ h, transpose_sub, transpose_add, transpose_one]
    rw [sub_mul, add_mul, one_mul, one_mul, mul_sub, mul_add, mul_one, ho]
    abel
  let S := fun v : Fin 3 → ℝ => !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]
  let P := fun B : M => ![B 0 1, B 0 2, B 1 2]
  have PS (v : Fin 3 → ℝ) : P (S v) = v := by
    funext i
    fin_cases i <;> rfl
  have SP (B : M) (h : Bᵀ = -B) : S (P B) = B := by
    have t (i j : Fin 3) : B j i = -B i j := congrFun (congrFun h i) j
    have d (i : Fin 3) : B i i = 0 := by linarith [t i i]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, P, d]
    all_goals exact (t _ _).symm
  have us (v : Fin 3 → ℝ) : IsUnit (1 + S v).det := by
    have e : (1 + S v).det = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [S, det_fin_three]
      ring
    rw [e, isUnit_iff_ne_zero]
    positivity
  have rot (v : Fin 3 → ℝ) : C (S v) ∈ G := by
    have t : (S v)ᵀ = -S v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    constructor
    · apply sand _ _ _ (us v)
      rw [← mul_assoc, ← transpose_mul, eqC _ (us v), mul_assoc, eqC _ (us v),
        mul_one, transpose_sub, transpose_add, transpose_one, t]
      noncomm_ring
    · have e := congrArg Matrix.det (eqC _ (us v))
      rw [det_mul, ← det_transpose (1 - S v), transpose_sub, transpose_one, t, sub_neg_eq_add] at e
      exact mul_right_cancel₀ (us v).ne_zero (e.trans (one_mul _).symm)
  let U := { A : G // A ∉ branchCut }
  let f := fun A : U => A.val.val
  have uf (A : U) : IsUnit (1 + f A).det :=
    isUnit_iff_ne_zero.mpr (fun e => A.property ((cut A.val).mpr e))
  let g := fun v : Fin 3 → ℝ => (⟨⟨C (S v), rot v⟩,
    fun h => (unitC _ (us v)).ne_zero ((cut ⟨_, rot v⟩).mp h)⟩ : U)
  have contC {X : Type} [TopologicalSpace X] (a : X → M) (ha : Continuous a)
      (hu : ∀ x, IsUnit (1 + a x).det) : Continuous fun x => C (a x) := by
    apply (continuous_const.sub ha).mul
    rw [continuous_iff_continuousAt]
    intro x
    have h : ContinuousAt Ring.inverse (1 + a x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hu x).ne_zero
    have hc : Continuous (fun y => (1 : M) + a y) := continuous_const.add ha
    exact (continuousAt_matrix_inv (1 + a x) h).comp (f := fun y => (1 : M) + a y) hc.continuousAt
  have hs : Continuous S := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [S] <;> fun_prop
  have hp : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [P] <;> fun_prop
  refine ⟨{ toFun := fun A : U => P (C (f A)), invFun := g,
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    change C (S (P (C (f A)))) = f A
    rw [SP _ (skew A.val (uf A)), invC _ (uf A)]
  · intro v
    change P (C (C (S v))) = v
    rw [invC _ (us v), PS]
  · exact hp.comp (contC f (continuous_subtype_val.comp continuous_subtype_val) uf)
  · exact ((contC S hs us).subtype_mk _).subtype_mk _
