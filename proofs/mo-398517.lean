import OMAStatements.S_mo_398517
import Mathlib

/-!
Conjugation respects products, and cyclicity and multiplicativity give the invariants.
Compute the two centralizers entrywise and expand the polynomial identities.
-/

open OMA.S_mo_398517 in
theorem OMA.solution : type_of% @OMA.S_mo_398517.main := by
  have assoc {K : Type} [CommRing K] (A B C : Fin 2 → Fin 2 → K) :
      mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
    funext i j
    unfold mat2Mul
    ring
  have left {K : Type} [CommRing K] (A : Fin 2 → Fin 2 → K) :
      mat2Mul mat2One A = A := by
    funext i j
    fin_cases i <;> simp [mat2Mul, mat2One, mat2]
  have right {K : Type} [CommRing K] (A : Fin 2 → Fin 2 → K) :
      mat2Mul A mat2One = A := by
    funext i j
    fin_cases j <;> simp [mat2Mul, mat2One, mat2]
  have trivialB {K : Type} [CommRing K] (g : ℕ) (A B : ℕ → Fin 2 → Fin 2 → K)
      (h : ∀ i, i < g → isInvPair (A i) (B i)) :
      isSurfaceRep g A B (fun _ => mat2One) (fun _ => mat2One) := by
    refine ⟨fun i hi => ⟨h i hi, left _, left _⟩, ?_⟩
    induction g with
    | zero => rfl
    | succ g ih =>
      rw [mat2Prod, ih (fun i hi => h i (by omega)), left]
      simp only [mat2Comm, right, (h g g.lt_succ_self).1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ P Q h
    have mul (A B : Fin 2 → Fin 2 → K) :
        mat2Mul (mat2Conj P Q A) (mat2Conj P Q B) = mat2Conj P Q (mat2Mul A B) := by
      unfold mat2Conj
      rw [assoc, ← assoc Q, ← assoc Q, h.2, left, assoc, assoc, assoc]
    have one : mat2Conj P Q mat2One = mat2One := by rw [mat2Conj, right, h.1]
    constructor
    · rintro g A B C D ⟨hi, hp⟩
      constructor
      · intro i hi'
        obtain ⟨⟨a,b⟩,c,d⟩ := hi i hi'
        simp only [isInvPair, mul, a, b, c, d, one, and_self]
      · have prod (f : ℕ → Fin 2 → Fin 2 → K) (n : ℕ) :
            mat2Prod n (fun i => mat2Conj P Q (f i)) = mat2Conj P Q (mat2Prod n f) := by
          induction n with
          | zero => exact one.symm
          | succ n ih => rw [mat2Prod, ih, mul, mat2Prod]
        unfold mat2Comm at hp ⊢
        simp only [mul, prod, hp, one]
    · intro M N
      have tr (A B : Fin 2 → Fin 2 → K) : mat2Tr (mat2Mul A B) = mat2Tr (mat2Mul B A) := by
        unfold mat2Tr mat2Mul
        ring
      have det (A B : Fin 2 → Fin 2 → K) :
          mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
        unfold mat2Det mat2Mul
        ring
      have t (A : Fin 2 → Fin 2 → K) : mat2Tr (mat2Conj P Q A) = mat2Tr A := by
        rw [mat2Conj, tr, ← assoc, h.2, left]
      refine ⟨t M, ?_, by rw [mul, t]⟩
      rw [mat2Conj, det, det, mul_comm _ (mat2Det Q), ← mul_assoc, ← det, h.2]
      simp [mat2Det, mat2One, mat2]
  · intro K _ h
    refine ⟨trivialB _ _ _ (fun _ _ => ⟨left _, left _⟩), trivialB _ _ _ ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, unipShear, mat2One, mat2]
    · simp [mat2Det, unipShear, mat2One, mat2]
    · intro t u ht
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mat2Conj, mat2Mul, diag2, mat2, unipShear, ht]
    · intro P Q hp he
      rw [mat2Conj, right, hp.1] at he
      exact h (congrFun (congrFun he.symm 0) 1)
    · intro P
      constructor
      · intro he
        have a := congrFun (congrFun he 0) 0
        have b := congrFun (congrFun he 0) 1
        simp [mat2Mul, unipShear, mat2, add_comm] at a b
        rw [add_comm (P 0 0)] at b
        exact ⟨a, add_left_cancel b⟩
      · rintro ⟨a,b⟩
        change P 1 0 = 0 at a
        change P 0 0 = P 1 1 at b
        funext i j
        fin_cases i <;> fin_cases j <;> simp [mat2Mul, unipShear, mat2, a, b]
        exact add_comm _ _
    · intro a d hne
      refine ⟨by rw [left, right], fun he => hne ?_⟩
      simpa [mat2Mul, diag2, unipShear, mat2] using congrFun (congrFun he 0) 1
  · intro K _ a b d e ha hd reg
    dsimp only
    constructor
    · apply trivialB
      intro i _
      split <;> constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, diag2, swapMat, mat2One, mat2, ha, hd, mul_comm b a, mul_comm e d]
    · intro P
      constructor
      · rintro ⟨h,s⟩
        have u := congrFun (congrFun h 0) 1
        have v := congrFun (congrFun h 1) 0
        have w := congrFun (congrFun s 0) 1
        simp [mat2Mul, diag2, swapMat, mat2] at u v w
        have x := reg (P 0 1) (by linear_combination -u)
        have y := reg (P 1 0) (by linear_combination v)
        refine ⟨P 1 1, ?_⟩
        funext i j
        fin_cases i <;> fin_cases j <;> simp [diag2, mat2, x, y, w]
      · rintro ⟨c,rfl⟩
        constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
          simp [mat2Mul, diag2, swapMat, mat2, mul_comm]
  · intro K _ q g hg
    unfold ePolyStackGL1 ePolyGitGL1
    generalize hn : 2 * g = n
    cases n with
    | zero => omega
    | succ n => exact mul_comm _ _
  · intro K _ q
    simp only [ePolyGL2, ePolyPGL2, ePolyStackGL2G1, ePolyGitGL2G1, powNat]
    exact ⟨by ring, by ring, by ring⟩
  · intro K _ dom q h0 h1 he
    have h : q * ((q - 1) * ((q - 1) * (q - 1))) = 0 := by
      simp only [ePolyStackGL2G1, ePolyGitGL2G1, powNat] at he
      linear_combination -he
    have h' := sub_ne_zero.mpr h1
    exact h' ((dom _ _ ((dom _ _ ((dom _ _ h).resolve_left h0)).resolve_left h')).resolve_left h')
