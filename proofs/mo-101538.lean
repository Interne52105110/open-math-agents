import OMAStatements.S_mo_101538
import Mathlib

/-!
Split the doubled index into two blocks. Even matrices are doubles,
and conjugating by an integral inverse recovers the original double.
-/

open OMA.S_mo_101538 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  have fs : ∀ {n} (f : Fin n → ℤ), finSumInt f = ∑ i, f i := by
    intro n
    induction n with
    | zero => simp [finSumInt]
    | succ n ih => intro f; rw [finSumInt, ih, Fin.sum_univ_castSucc]; rfl
  let M {n} (A : Mat n ℤ) := Matrix.of A
  have mm {n} (A B : Mat n ℤ) : M (matMul A B) = M A * M B := by
    ext i j
    exact fs _
  have mid (n) : M (matId n) = 1 := by ext i j; simp [M, matId, Matrix.one_apply]
  have inj {n} (A B : Mat n ℤ) : A = B ↔ M A = M B := Iff.rfl
  have act {n} (A B H : Mat n ℤ) :
      M (sympAct A B H) = M A * M H * (M A)ᵀ + (M B + M B) := by
    unfold sympAct
    change M (matMul _ _) + M (matScale 2 B) = _
    rw [mm, mm]
    congr 1
    ext i j
    exact two_mul _ 
  have even {n} (H : Mat n ℤ) : IsEvenMat H ↔ ∃ C, M H = C + C := by
    constructor
    · intro h
      unfold IsEvenMat at h
      choose c hc using h
      exact ⟨M c, Matrix.ext fun i j => (hc i j).trans (two_mul _)⟩
    · rintro ⟨C,h⟩ i j
      exact ⟨C i j, (congrArg (fun X => X i j) h).trans (two_mul _).symm⟩
  have par (g) (A B H : Mat g ℤ) (ha : IsGLInt A) :
      IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
    obtain ⟨U,hu,_⟩ := ha
    rw [inj, mm, mid] at hu
    rw [even, even, act]
    constructor
    · rintro ⟨C,h⟩
      refine ⟨M U * (C - M B) * (M U)ᵀ, ?_⟩
      have e : C - M B + (C - M B) = M A * M H * (M A)ᵀ := by
        rw [← add_sub_cancel_right (M A * M H * (M A)ᵀ) (M B + M B), h]
        abel
      rw [← add_mul, ← mul_add, e, ← mul_assoc, ← mul_assoc, hu, one_mul,
        mul_assoc, ← transpose_mul, hu, transpose_one, mul_one]
    · rintro ⟨C,h⟩
      exact ⟨M A * C * (M A)ᵀ + M B, by rw [h, mul_add, add_mul]; abel⟩
  have obs {g} (H : Mat g ℤ) (i j : Fin g) (h : H i j = 1)
      (A B : Mat g ℤ) (ha : IsGLInt A) (he : sympAct A B H = matZero g) : False := by
    obtain ⟨m,hm⟩ := (par g A B H ha).mp (by rw [he]; exact fun _ _ => ⟨0,rfl⟩) i j
    omega
  refine ⟨?_, ?_, ⟨par, ?_⟩, ⟨⟨fun _ _ => rfl, obs rhombicH1 0 0 rfl⟩,
    ⟨by intro i j; simp [nonDividingH2, eq_comm], obs nonDividingH2 0 1 rfl⟩⟩⟩
  · intro g H
    let e : Fin g ⊕ Fin g ≃ Fin (g + g) := finSumFinEquiv
    let F (A : Mat (g+g) ℤ) := (M A).submatrix e e
    have eq (A B) : A = B ↔ F A = F B := by
      constructor
      · exact congrArg F
      · intro h
        funext i j
        obtain ⟨a,rfl⟩ := e.surjective i
        obtain ⟨b,rfl⟩ := e.surjective j
        exact congrArg (fun X => X a b) h
    have mul (A B) : F (matMul A B) = F A * F B := by
      unfold F
      rw [mm, submatrix_mul_equiv _ _ e e e]
    have r : F (realInvMat H) = fromBlocks 1 (M H) 0 (-1) := by
      ext (i|i) (j|j) <;>
        simp [F, M, e, realInvMat, Matrix.one_apply, Fin.ext_iff, i.isLt, j.isLt]
      split <;> simp
    have s : F (sympJ g) = fromBlocks (0 : Matrix (Fin g) (Fin g) ℤ) 1 (-1) 0 := by
      ext (i|i) (j|j) <;>
        simp [F, e, M, sympJ, Matrix.one_apply, Fin.ext_iff, i.isLt, j.isLt]
      split <;> simp
    have t : F (matTranspose (realInvMat H)) = (F (realInvMat H))ᵀ := rfl
    have u : F (matNeg (sympJ g)) = -F (sympJ g) := rfl
    have v : F (matId (g+g)) = 1 := by unfold F; rw [mid, submatrix_one_equiv]
    rw [eq, eq (matMul (matMul _ _) _), mul, mul, mul, t, u, v, r, s]
    constructor
    · simp [fromBlocks_multiply, fromBlocks_one]
    · have hsym : IsSymmetric H ↔ (M H)ᵀ = M H :=
        ⟨fun h => Matrix.ext fun i j => h j i, fun h i j => congrArg (fun X => X j i) h⟩
      simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg,
        fromBlocks_inj, hsym, add_neg_eq_zero]
      exact eq_comm
  · intro g k _ hk
    have h (H : Mat g ℤ) (Z : ComplexMat g k) :
        IsRealPeriodFor H Z ↔ ∀ i j, ((2 : ℤ) : k) * Z.re i j = (H i j : k) := by
      simp only [IsRealPeriodFor, Int.cast_ofNat, two_mul, eq_neg_add_iff_add_eq]
    refine ⟨h, fun Z => ?_⟩
    rw [h]
    simp only [matZero, Int.cast_zero, mul_eq_zero, hk, false_or, IsPurelyImaginary]
  · intro g H
    have h (B : Mat g ℤ) : sympAct (matId g) B H = matZero g ↔ ∀ i j, H i j + (B i j + B i j) = 0 := by
      rw [inj, act, mid, one_mul, transpose_one, mul_one]
      exact Matrix.ext_iff.symm
    constructor
    · rintro ⟨B,hb,he⟩
      rw [h] at he
      constructor
      · intro i j
        have := he i j
        have := he j i
        have := hb i j
        omega
      · intro i j
        exact ⟨-B i j, by have := he i j; omega⟩
    · rintro ⟨hs,he⟩
      refine ⟨fun i j => -(H i j / 2), fun i j => by dsimp; rw [hs i j], (h _).mpr ?_⟩
      intro i j
      obtain ⟨m,hm⟩ := he i j
      omega
