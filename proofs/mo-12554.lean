import OMAStatements.S_mo_12554
import Mathlib

/-!
Each step contributes its head minus its tail, so internal vertices cancel.
The Laplacian energy is a sum of squares, giving the kernel description.
-/

open OMA.S_mo_12554 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_12554.main := by
  have walk (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (s t : E → V)
      (a : E × Bool) (l : List (E × Bool)) (h : IsOrientedWalk s t (a :: l)) (v : V) :
      (incidenceMat s t).mulVec (walkChain (a :: l)) v =
        (if v = stepHead s t (l.getLastD a) then 1 else 0) -
        (if v = stepTail s t a then 1 else 0) := by
    have step (b : E × Bool) (r : List (E × Bool)) :
        (incidenceMat s t).mulVec (walkChain (b :: r)) v =
        ((if v = stepHead s t b then 1 else 0) - (if v = stepTail s t b then 1 else 0)) +
          (incidenceMat s t).mulVec (walkChain r) v := by
      rcases b with ⟨e, _ | _⟩ <;>
        simp [Matrix.mulVec, dotProduct, walkChain, mul_add, Finset.sum_add_distrib,
          mul_ite, incidenceMat, stepHead, stepTail]
    induction l generalizing a with
    | nil => rw [step]; simp [walkChain]
    | cons b r ih =>
      rw [IsOrientedWalk] at h
      rw [step, ih b h.2, h.1]
      have last : (b :: r).getLastD a = r.getLastD b := by cases r <;> rfl
      rw [last]
      abel
  refine ⟨?_, walk, ?_, ?_, ?_⟩
  · intro V E _ _ _ s t
    have col (e : E) : ∑ v, incidenceMat s t v e = 0 := by
      simp [incidenceMat, Finset.sum_sub_distrib]
    refine ⟨col, fun x => ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, col]
  · intro V E F _ _ _ s t bd h
    ext v f
    change (incidenceMat s t).mulVec (walkChain (bd f)) v = 0
    specialize h f
    cases he : bd f with
    | nil => simp [walkChain]
    | cons a l =>
      rw [he, IsClosedWalk] at h
      rw [walk V E s t a l h.1, h.2, sub_self]
  · intro V E _ _ s t x
    simp [funext_iff, Matrix.mulVec, dotProduct, incidenceMat, sub_mul, ite_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
  · intro V E F _ _ _ A B
    have energy (x : E → ℤ) :
        dotProduct x ((laplacian1 A B).mulVec x) =
        dotProduct (A.mulVec x) (A.mulVec x) +
        dotProduct (B.transpose.mulVec x) (B.transpose.mulVec x) := by
      rw [laplacian1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_add, dotProduct_mulVec x, dotProduct_mulVec x, Matrix.vecMul_transpose,
        Matrix.mulVec_transpose]
    refine ⟨by simp [laplacian1], energy, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        have h := energy x
        rw [hx, dotProduct_zero] at h
        have pos {T : Type} [Fintype T] (y : T → ℤ) : 0 ≤ dotProduct y y :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
        have vanish {T : Type} [Fintype T] (y : T → ℤ) (hy : dotProduct y y = 0) :
            y = 0 := by
          funext i
          have hi := (Finset.sum_eq_zero_iff_of_nonneg
            (s := Finset.univ) (f := fun j => y j * y j)
            (fun j _ => mul_self_nonneg (y j))).mp hy i (Finset.mem_univ _)
          exact mul_self_eq_zero.mp hi
        have pa := pos (A.mulVec x)
        have pb := pos (B.transpose.mulVec x)
        exact ⟨vanish _ (by linarith), vanish _ (by linarith)⟩
      · rintro ⟨ha, hb⟩
        rw [laplacian1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ha, hb, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    · intro h u y
      rw [Matrix.mulVec_transpose, ← dotProduct_mulVec,
        Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
