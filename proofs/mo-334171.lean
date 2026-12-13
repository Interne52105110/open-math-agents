import OMAStatements.S_mo_334171
import Mathlib

/-!
Compute each matrix entry using the two inverse relations.
At degree one the Laurent identities kill the second column, precluding a right inverse.
-/

open OMA.S_mo_334171 in
theorem OMA.solution : type_of% @OMA.S_mo_334171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ z w s hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matDet, bundleTrans]
    all_goals
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matOne, matDiag, bundleTrans, bundleTransInv] <;> grind
  · intro R _ k z w t u hz ht
    have hu : t ^ k * u ^ k = 1 := by rw [← mul_pow, ht, one_pow]
    generalize t ^ k = a, u ^ k = b at hu ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, gaugeInf]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matOne, gaugeInf, gaugeInfInv] <;> grind
    · simp [matDet, gaugeZero]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matOne, gaugeZero, gaugeZeroInv]
      grind
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matDiag, gaugeInf, gaugeZero, bundleTrans] <;> grind
  · rintro R _ h ⟨a,b,c,d,e,f,g,i,j,k,l,m,_,hb,_,hd,hm⟩
    have hf : (0 : R) = f 0 := congrFun hb 1
    have hi : (0 : R) = i 0 := congrFun hd 1
    have entry (x y : Fin 2) := congrFun (congrFun hm x) y
    have A := entry 0 0
    have B := entry 1 0
    have C := entry 1 1
    simp [matMul, matOne, ← hf, ← hi] at A B C
    apply h
    calc
      0 = (g 0 * j 0) * (e 0 * k 0) := by rw [B, zero_mul]
      _ = (e 0 * j 0) * (g 0 * k 0) := by ring
      _ = 1 := by rw [A, C, one_mul]
