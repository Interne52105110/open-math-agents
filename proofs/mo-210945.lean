import OMAStatements.S_mo_210945
import Mathlib

/-!
Expand the small ranks. Compare equal products using zero entries for tensors
and the pairs (-1,4) and (2,-2) for the symmetric square.
-/

open OMA.S_mo_210945 in
theorem OMA.solution : type_of% @OMA.S_mo_210945.main := by
  have app (a b : List ℤ) : listProd (a ++ b) = listProd a * listProd b := by
    induction a with
    | nil => simp [listProd]
    | cons x a ih => simp [listProd,ih,mul_assoc]
  have nz (l : List ℤ) : listProd l ≠ 0 ↔ ∀ x ∈ l, x ≠ 0 := by
    induction l with
    | nil => simp [listProd]
    | cons x l ih => simp [listProd,ih]
  have good (l : List ℤ) (h : ∀ x ∈ l, x = -1 ∨ x = 4) :
      listProd (complexSym2Summands l) ≠ 0 := by
    induction l with
    | nil => simp [complexSym2Summands,listProd]
    | cons a l ih =>
      have ha := h a (by simp)
      have hl : ∀ x ∈ l, x = -1 ∨ x = 4 := fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [complexSym2Summands,List.cons_append,listProd,app]
      refine mul_ne_zero (by omega) (mul_ne_zero ((nz _).mpr ?_) (ih hl))
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have := hl x hx
      omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r s
    simp [w1Tensor,w1Sym2]
  · exact ⟨fun x y => y*y-x*x,by simp [eulerRealTensor,realTensorSummands,eulerClass,listProd]⟩
  · exact ⟨fun x y => x+y,by simp [eulerComplexTensor,complexTensorSummands,eulerClass,listProd]⟩
  · exact ⟨fun x => 2*x,by simp [eulerComplexSym2,complexSym2Summands,eulerClass,listProd]⟩
  · rintro (_|⟨x,xs⟩) h
    · exact (h rfl).elim
    · simp [eulerRealSym2,realSym2Summands,listProd]
  · intro x y
    simp [eulerComplexSym2,complexSym2Summands,eulerClass,listProd,c1]
    ring
  · rintro m n hm hn ⟨f,h⟩
    let ys := (-1 : ℤ) :: List.replicate (n-1) (-1)
    have len : ys.length = n := by simp [ys]; omega
    have nonzero (k : ℕ) : eulerRealTensor (List.replicate k 0) ys ≠ 0 := by
      unfold eulerRealTensor
      induction k with
      | zero => simp [realTensorSummands,listProd]
      | succ k ih =>
        rw [List.replicate_succ,realTensorSummands,app]
        refine mul_ne_zero ((nz _).mpr ?_) ih
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        have ex : x = -1 := by
          rcases List.mem_cons.mp hx with e | e
          · exact e
          · exact (List.mem_replicate.mp e).2
        rw [ex]
        decide
    let l := List.replicate (m-2) (0 : ℤ)
    have a := h (0 :: 0 :: l) ys (by simp [l]; omega) len
    have b := h (1 :: 0 :: l) ys (by simp [l]; omega) len
    have p : eulerClass (0 :: 0 :: l) = eulerClass (1 :: 0 :: l) := by
      simp [eulerClass,listProd]
    have z : eulerRealTensor (1 :: 0 :: l) ys = 0 := by
      simp [eulerRealTensor,realTensorSummands,ys,listProd]
    apply nonzero (m-2+1+1)
    rw [List.replicate_succ,List.replicate_succ]
    exact a.trans ((congrArg (fun x => f x (eulerClass ys)) p).trans (b.symm.trans z))
  · rintro m n hm hn ⟨f,h⟩
    let ys := (-1 : ℤ) :: List.replicate (n-1) (-1)
    have len : ys.length = n := by simp [ys]; omega
    have nonzero (k : ℕ) : eulerComplexTensor (List.replicate k 0) ys ≠ 0 := by
      unfold eulerComplexTensor
      induction k with
      | zero => simp [complexTensorSummands,listProd]
      | succ k ih =>
        rw [List.replicate_succ,complexTensorSummands,app]
        refine mul_ne_zero ((nz _).mpr ?_) ih
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        have ex : x = -1 := by
          rcases List.mem_cons.mp hx with e | e
          · exact e
          · exact (List.mem_replicate.mp e).2
        rw [ex]
        decide
    let l := List.replicate (m-2) (0 : ℤ)
    have a := h (0 :: 0 :: l) ys (by simp [l]; omega) len
    have b := h (1 :: 0 :: l) ys (by simp [l]; omega) len
    have p : eulerClass (0 :: 0 :: l) = eulerClass (1 :: 0 :: l) := by
      simp [eulerClass,listProd]
    have z : eulerComplexTensor (1 :: 0 :: l) ys = 0 := by
      simp [eulerComplexTensor,complexTensorSummands,ys,listProd]
    apply nonzero (m-2+1+1)
    rw [List.replicate_succ,List.replicate_succ]
    exact a.trans ((congrArg (fun x => f x (eulerClass ys)) p).trans (b.symm.trans z))
  · rintro m hm ⟨f,h⟩
    let l := List.replicate (m-2) (4 : ℤ)
    have a := h (-1 :: 4 :: l) (by simp [l]; omega)
    have b := h (2 :: -2 :: l) (by simp [l]; omega)
    have p : eulerClass (-1 :: 4 :: l) = eulerClass (2 :: -2 :: l) := by
      simp only [eulerClass,listProd]
      ring
    have z : eulerComplexSym2 (2 :: -2 :: l) = 0 := by
      simp [eulerComplexSym2,complexSym2Summands,listProd]
    refine good (-1 :: 4 :: l) ?_ ?_
    · intro x hx
      simp [l] at hx
      omega
    · exact a.trans ((congrArg f p).trans (b.symm.trans z))
