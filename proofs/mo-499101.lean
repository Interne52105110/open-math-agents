import OMAStatements.S_mo_499101
import Mathlib

/-!
Everything is a polynomial identity once the index bookkeeping (minors, signs, Fin
literals) has been evaluated; `ring` then closes it. The multiplicativity of the explicit
4 x 4 determinant is obtained by identifying it with Mathlib's determinant (Laplace
expansion along the first row), and the vanishing statements by a finite case split on
which pentahedral forms vanish.
-/

open OMA.S_mo_499101 in
theorem OMA.solution : type_of% @OMA.S_mo_499101.main := by
  have m00 : minorIdx 0 0 = 1 := by decide
  have m01 : minorIdx 0 1 = 2 := by decide
  have m02 : minorIdx 0 2 = 3 := by decide
  have m10 : minorIdx 1 0 = 0 := by decide
  have m11 : minorIdx 1 1 = 2 := by decide
  have m12 : minorIdx 1 2 = 3 := by decide
  have m20 : minorIdx 2 0 = 0 := by decide
  have m21 : minorIdx 2 1 = 1 := by decide
  have m22 : minorIdx 2 2 = 3 := by decide
  have m30 : minorIdx 3 0 = 0 := by decide
  have m31 : minorIdx 3 1 = 1 := by decide
  have m32 : minorIdx 3 2 = 2 := by decide
  have cs0 : Fin.castSucc (0 : Fin 4) = (0 : Fin 5) := by decide
  have cs1 : Fin.castSucc (1 : Fin 4) = (1 : Fin 5) := by decide
  have cs2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := by decide
  have cs3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := by decide
  have sa00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have sa01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have sa02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have sa10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
  have sa11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
  have sa12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have sa20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
  have sa21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
  have sa22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have sa30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
  have sa31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
  have sa32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  have sc0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have sc1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
  have sc2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
  have v0 : ((0 : Fin 4) : ℕ) = 0 := by decide
  have v1 : ((1 : Fin 4) : ℕ) = 1 := by decide
  have v2 : ((2 : Fin 4) : ℕ) = 2 := by decide
  have v3 : ((3 : Fin 4) : ℕ) = 3 := by decide
  have hfin5 : ∀ P : Fin 5 → Prop, P 0 → P 1 → P 2 → P 3 → P 4 → ∀ i, P i := by
    intro P h0 h1 h2 h3 h4 i
    fin_cases i <;> assumption
  have hfin4 : ∀ P : Fin 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P h0 h1 h2 h3 i
    fin_cases i <;> assumption
  have hfin4' : ∀ P : Fin 4 → Prop, P ⟨0, by decide⟩ → P ⟨1, by decide⟩ →
      P ⟨2, by decide⟩ → P ⟨3, by decide⟩ → ∀ i, P i := by
    intro P h0 h1 h2 h3 i
    fin_cases i <;> assumption
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ lam x
    have p0 : pentaForm x 0 = x 0 := rfl
    have p1 : pentaForm x 1 = x 1 := rfl
    have p2 : pentaForm x 2 = x 2 := rfl
    have p3 : pentaForm x 3 = x 3 := rfl
    have h1a : det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
      simp +decide only [det4, cofactor4, det3, m00, m01, m02,
        sylvesterHessian, sylvesterHessianPoly, cs0, cs1, cs2, cs3,
        p0, p1, p2, p3, ↓reduceIte]
      ring
    have h1b : ∀ (M : Fin 4 → Fin 4 → R) (i j : Fin 4),
        mul4 M (adj4 M) i j = if i = j then det4 M else 0 := by
      intro M
      refine hfin4 _ ?_ ?_ ?_ ?_ <;> refine hfin4 _ ?_ ?_ ?_ ?_ <;>
        simp +decide only [mul4, adj4, det4, cofactor4, det3, m00, m01, m02, m10, m11, m12,
          m20, m21, m22, m30, m31, m32, ↓reduceIte] <;> ring
    have h1c : entrywiseSum4 (sylvesterHessian lam x) (adj4 (sylvesterHessian lam x)) =
        4 * det4 (sylvesterHessian lam x) := by
      simp +decide only [entrywiseSum4, adj4, det4, cofactor4, det3, m00, m01, m02, m10, m11,
        m12, m20, m21, m22, m30, m31, m32, sylvesterHessian, cs0, cs1, cs2, cs3, ↓reduceIte]
      ring
    intro A B
    exact ⟨h1a, fun i j => h1b _ i j, h1c⟩
  · intro R _ lam x
    have p0 : pentaForm x 0 = x 0 := rfl
    have p1 : pentaForm x 1 = x 1 := rfl
    have p2 : pentaForm x 2 = x 2 := rfl
    have p3 : pentaForm x 3 = x 3 := rfl
    have h1a : det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
      simp +decide only [det4, cofactor4, det3, m00, m01, m02,
        sylvesterHessian, sylvesterHessianPoly, cs0, cs1, cs2, cs3,
        p0, p1, p2, p3, ↓reduceIte]
      ring
    have h2i : ∀ p q : Fin 5, p < q → pentaForm x p = 0 → pentaForm x q = 0 →
        sylvesterHessianPoly lam x = 0 := by
      refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;> refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hpq hp hq
         simp +decide only [sylvesterHessianPoly, hp, hq, mul_zero, zero_mul, add_zero]
           at hpq ⊢)
    have h2g : ∀ i : Fin 4, ∀ p q r : Fin 5, p < q → q < r →
        pentaForm x p = 0 → pentaForm x q = 0 → pentaForm x r = 0 →
        hessianGrad lam x i = 0 := by
      refine hfin4' _ ?_ ?_ ?_ ?_ <;> refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;>
        refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;> refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;>
        (intro hpq hqr hp hq hr
         simp +decide only [hessianGrad, hp, hq, hr, mul_zero, zero_mul, add_zero, sub_self]
           at hpq hqr ⊢)
    exact ⟨fun p q hpq hp hq => h1a.trans (h2i p q hpq hp hq),
      fun p q r hpq hqr hp hq hr => ⟨h1a.trans (h2i p q hpq hp hq),
        fun i => h2g i p q r hpq hqr hp hq hr⟩⟩
  · intro R _ P lam y
    have hsum : ∀ z : Fin 4 → R, pentaForm z 0 + pentaForm z 1 + pentaForm z 2 +
        pentaForm z 3 + pentaForm z 4 = 0 := by
      intro z
      show z 0 + z 1 + z 2 + z 3 + -(z 0 + z 1 + z 2 + z 3) = 0
      ring
    have hdetM : ∀ M : Fin 4 → Fin 4 → R,
        det4 M = (Matrix.of M : Matrix (Fin 4) (Fin 4) R).det := by
      intro M
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp +decide only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
        sa00, sa01, sa02, sa10, sa11, sa12, sa20, sa21, sa22, sa30, sa31, sa32,
        sc0, sc1, sc2, v0, v1, v2, v3, det4, cofactor4, det3,
        m00, m01, m02, m10, m11, m12, m20, m21, m22, m30, m31, m32, ↓reduceIte]
      ring
    have hmulM : ∀ A B : Fin 4 → Fin 4 → R,
        (Matrix.of (mul4 A B) : Matrix (Fin 4) (Fin 4) R) = Matrix.of A * Matrix.of B := by
      intro A B
      ext i j
      simp only [Matrix.of_apply, mul4, Matrix.mul_apply, Fin.sum_univ_four]
    have hT : ∀ A : Fin 4 → Fin 4 → R,
        (Matrix.of (transpose4 A) : Matrix (Fin 4) (Fin 4) R) = (Matrix.of A).transpose :=
      fun A => rfl
    refine ⟨hsum _, ?_⟩
    have e : det4 (mul4 (transpose4 P) (mul4 (sylvesterHessian lam (applyMat4 P y)) P)) =
        det4 P * (det4 (sylvesterHessian lam (applyMat4 P y)) * det4 P) := by
      rw [hdetM (mul4 (transpose4 P) (mul4 (sylvesterHessian lam (applyMat4 P y)) P)),
        hmulM, hmulM, Matrix.det_mul, Matrix.det_mul, hT, Matrix.det_transpose,
        ← hdetM P, ← hdetM (sylvesterHessian lam (applyMat4 P y))]
    rw [e]
    ring
  · intro K _ h6 lam mu
    have p0 : ∀ z : Fin 4 → K, pentaForm z 0 = z 0 := fun _ => rfl
    have p1 : ∀ z : Fin 4 → K, pentaForm z 1 = z 1 := fun _ => rfl
    have p2 : ∀ z : Fin 4 → K, pentaForm z 2 = z 2 := fun _ => rfl
    have p3 : ∀ z : Fin 4 → K, pentaForm z 3 = z 3 := fun _ => rfl
    have p4 : ∀ z : Fin 4 → K, pentaForm z 4 = -(z 0 + z 1 + z 2 + z 3) := fun _ => rfl
    have r0 : ∀ F : (Fin 4 → K) → K, recoverLam F 0 = F (stdBasis 0) +
        (F (stdBasis 0) + F (stdBasis 1) -
          F (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0)) / 6 := fun _ => rfl
    have r1 : ∀ F : (Fin 4 → K) → K, recoverLam F 1 = F (stdBasis 1) +
        (F (stdBasis 0) + F (stdBasis 1) -
          F (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0)) / 6 := fun _ => rfl
    have r2 : ∀ F : (Fin 4 → K) → K, recoverLam F 2 = F (stdBasis 2) +
        (F (stdBasis 0) + F (stdBasis 1) -
          F (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0)) / 6 := fun _ => rfl
    have r3 : ∀ F : (Fin 4 → K) → K, recoverLam F 3 = F (stdBasis 3) +
        (F (stdBasis 0) + F (stdBasis 1) -
          F (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0)) / 6 := fun _ => rfl
    have r4 : ∀ F : (Fin 4 → K) → K, recoverLam F 4 =
        (F (stdBasis 0) + F (stdBasis 1) -
          F (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0)) / 6 := fun _ => rfl
    have hrec : ∀ (lam' : Fin 5 → K) (k : Fin 5),
        recoverLam (sylvesterCubic lam') k = lam' k := by
      intro lam'
      have hF0 : sylvesterCubic lam' (stdBasis 0) = lam' 0 - lam' 4 := by
        simp +decide only [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis, ↓reduceIte]
        ring
      have hF1 : sylvesterCubic lam' (stdBasis 1) = lam' 1 - lam' 4 := by
        simp +decide only [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis, ↓reduceIte]
        ring
      have hF2 : sylvesterCubic lam' (stdBasis 2) = lam' 2 - lam' 4 := by
        simp +decide only [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis, ↓reduceIte]
        ring
      have hF3 : sylvesterCubic lam' (stdBasis 3) = lam' 3 - lam' 4 := by
        simp +decide only [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis, ↓reduceIte]
        ring
      have hF01 : sylvesterCubic lam'
          (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : K) else 0) =
          lam' 0 + lam' 1 - 8 * lam' 4 := by
        simp +decide only [sylvesterCubic, p0, p1, p2, p3, p4, ↓reduceIte]
        ring
      have hl4 : (lam' 0 - lam' 4 + (lam' 1 - lam' 4) - (lam' 0 + lam' 1 - 8 * lam' 4)) / 6 =
          lam' 4 := by
        rw [div_eq_iff h6]
        ring
      refine hfin5 _ ?_ ?_ ?_ ?_ ?_
      · rw [r0, hF0, hF1, hF01, hl4]
        ring
      · rw [r1, hF1, hF0, hF01, hl4]
        ring
      · rw [r2, hF2, hF0, hF1, hF01, hl4]
        ring
      · rw [r3, hF3, hF0, hF1, hF01, hl4]
        ring
      · rw [r4, hF0, hF1, hF01, hl4]
    refine ⟨hrec lam, ?_⟩
    intro h k
    have e : sylvesterCubic lam = sylvesterCubic mu := funext h
    exact (hrec lam k).symm.trans ((congrArg (fun F => recoverLam F k) e).trans (hrec mu k))
  · intro R _ lam x t
    have hq : ∀ (v : Fin 5 → R) (s : R), quinticResolvent v s =
        (s - v 0) * (s - v 1) * (s - v 2) * (s - v 3) * (s - v 4) := by
      intro v s
      simp only [quinticResolvent]
      ring
    have hroot : ∀ (v : Fin 5 → R) (k : Fin 5), quinticResolvent v (v k) = 0 := by
      intro v
      refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;> (rw [hq]; ring)
    have hswap : ∀ (v : Fin 5 → R) (a b : Fin 5),
        quinticResolvent (fun k => if k = a then v b else if k = b then v a else v k) t =
          quinticResolvent v t := by
      intro v
      refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;> refine hfin5 _ ?_ ?_ ?_ ?_ ?_ <;>
        simp +decide only [quinticResolvent, ↓reduceIte] <;> ring
    intro u
    exact ⟨hq u t, fun k => hroot u k, rfl, fun a b => hswap u a b⟩
