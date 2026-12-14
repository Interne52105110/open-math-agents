import OMAStatements.S_mo_343798
import Mathlib

/-!
The skew matrices with vanishing symplectic trace have five free entries.
Compute the generator actions entrywise, and apply the Gamma duplication
identity and differentiability of the reciprocal factors.
-/

open OMA.S_mo_343798 in
theorem OMA.solution : type_of% @OMA.S_mo_343798.main := by
  have four (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    exact ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨a,b,c,d⟩ i => by fin_cases i <;> assumption⟩
  have ext4 (A B : Matrix (Fin 4) (Fin 4) ℂ) : A = B ↔ ∀ i j, A i j = B i j :=
    Matrix.ext_iff.symm
  have jt : J4.transpose = -J4 := by
    simp [ext4, four, J4]
  have jj : J4 * J4 = -1 := by
    simp [ext4, four, Matrix.mul_apply, Fin.sum_univ_four, J4, Matrix.one_apply]
  have tr (X : Matrix (Fin 4) (Fin 4) ℂ) :
      Matrix.trace (J4 * X) = X 2 0 + X 3 1 + -X 0 2 + -X 1 3 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, J4]
  refine ⟨jt, jj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isGSp4, jt, neg_mul, jj, neg_neg, one_mul, one_smul]
  · intro a b c ha hb
    simp [isGSp4, ext4, four, gsp4Diag, Matrix.diagonal_mul, Matrix.mul_diagonal, J4]
    all_goals split_ands <;> field_simp
  · let f : stdSpace →ₗ[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun X => ![X.val 0 2, X.val 0 1, X.val 2 3, X.val 0 3, X.val 1 2]
        map_add' := by intro x y; funext i; fin_cases i <;> rfl
        map_smul' := by intro c x; funext i; fin_cases i <;> rfl }
    have hi : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨X,hx⟩ h
      obtain ⟨hs,ht⟩ := hx
      rw [tr] at ht
      have s (i j : Fin 4) : X j i = -X i j := congrArg (fun A => A i j) hs
      have z (i : Fin 4) : X i i = 0 := by linear_combination (s i i) / 2
      have a : X 0 2 = 0 := congrFun h 0
      have b : X 0 1 = 0 := congrFun h 1
      have c : X 2 3 = 0 := congrFun h 2
      have d : X 0 3 = 0 := congrFun h 3
      have e : X 1 2 = 0 := congrFun h 4
      have g : X 1 3 = 0 := by linear_combination (s 0 2 + s 1 3 - ht) / 2 - a
      apply Subtype.ext
      change X = 0
      simp [ext4, four, z, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3, a,b,c,d,e,g]
    have hu : Function.Surjective f := by
      intro v
      let X : Matrix (Fin 4) (Fin 4) ℂ :=
        !![0, v 1, v 0, v 3; -v 1, 0, v 4, -v 0; -v 0, -v 4, 0, v 2; -v 3, v 0, -v 2, 0]
      refine ⟨⟨X, ?_, ?_⟩, ?_⟩
      · simp [ext4, four, X]
      · rw [tr]
        change -v 0 + v 0 + -v 0 + - -v 0 = 0
        ring
      · funext i; fin_cases i <;> rfl
    rw [(LinearEquiv.ofBijective f ⟨hi, hu⟩).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · rintro g c hg X ⟨hs,ht⟩
    constructor
    · simp [stdAction, Matrix.transpose_mul, hs, Matrix.mul_assoc]
    · unfold stdAction
      unfold isGSp4 at hg
      rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hg,
        Matrix.smul_mul, Matrix.trace_smul, ht, smul_zero, smul_zero]
  · intro i
    constructor
    · fin_cases i <;> simp [ext4, four, stdBasisVec]
    · rw [tr]
      fin_cases i <;> simp [stdBasisVec]
  · intro a b c ha hb hc
    simp [stdAction, ext4, four, gsp4Diag, Matrix.diagonal_mul, Matrix.mul_diagonal, stdBasisVec]
    all_goals split_ands <;> field_simp
  · simp [stdAction, ext4, four, Matrix.mul_apply, Fin.sum_univ_four, J4, stdBasisVec]
  · intro a b hb hab
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s; rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]; rfl
    · intro s; rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℝ_mul_Gammaℝ_add_one]; rfl
    · simp only [spinLFactor, mul_inv]
      apply Differentiable.mul <;> exact Complex.differentiable_Gammaℂ_inv.comp
        (differentiable_id.add_const _)
    · simp only [stdLFactor, mul_inv]
      apply Differentiable.mul
      · apply Differentiable.mul
        · exact Complex.differentiable_Gammaℝ_inv
        · exact Complex.differentiable_Gammaℂ_inv.comp ((differentiable_id.add_const _).sub_const _)
      · exact Complex.differentiable_Gammaℂ_inv.comp ((differentiable_id.add_const _).sub_const _)
    · intro s hs
      have h₁ : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have h₂ : (b : ℝ) ≤ a := by exact_mod_cast hab
      have nz (z : ℂ) (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
        rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
      unfold spinLFactor stdLFactor
      refine ⟨mul_ne_zero (nz _ ?_) (nz _ ?_),
        mul_ne_zero (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (nz _ ?_)) (nz _ ?_)⟩
      all_goals
        norm_num [Complex.div_re]
        linarith
