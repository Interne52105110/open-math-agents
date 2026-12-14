import OMAStatements.S_mo_22949
import Mathlib

/-!
Commutation with the two off-diagonal matrix units forces a scalar matrix.
Central units commute with these units after adding the identity.
-/

open OMA.S_mo_22949 in
theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  intro k _
  have mem (X : Matrix (Fin 2) (Fin 2) k) : X ∈ sl2 k ↔ X.trace = 0 := Iff.rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro g X hx
    rw [mem] at hx
    rw [mem]
    unfold Ad
    constructor
    · rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, hx]
    · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
        Matrix.det_one, one_mul]
  · intro g h X
    simp [Ad, mul_assoc]
  · intro g c X Y
    simp [Ad, mul_add, add_mul]
  intro g
  let A : Matrix (Fin 2) (Fin 2) k := !![0,1;0,0]
  let B : Matrix (Fin 2) (Fin 2) k := !![0,0;1,0]
  have scalar (a : g.val * A = A * g.val) (b : g.val * B = B * g.val)
      (X : Matrix (Fin 2) (Fin 2) k) : g.val * X = X * g.val := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) a
    have f := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) a
    have d := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) b
    simp [A,B, Matrix.mul_apply, Fin.sum_univ_two] at e f d
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← e, f, d, mul_comm]
  have iff (X : Matrix (Fin 2) (Fin 2) k) : Ad g X = X ↔ g.val * X = X * g.val := by
    unfold Ad
    constructor
    · intro h
      calc
        _ = g.val * X * ↑(g⁻¹) * g.val := by rw [mul_assoc, Units.inv_mul, mul_one]
        _ = _ := congrArg (· * g.val) h
    · intro h
      rw [h, mul_assoc, Units.mul_inv, mul_one]
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    apply Units.ext
    exact (scalar ((iff A).mp (h A (by simp [mem,A,Matrix.trace,Fin.sum_univ_two])))
      ((iff B).mp (h B (by simp [mem,B,Matrix.trace,Fin.sum_univ_two]))) y.val).symm
  · intro h X _
    have comm (M : Matrix (Fin 2) (Fin 2) k) (hm : M * M = 0) :
        g.val * M = M * g.val := by
      let y : GL (Fin 2) k := ⟨1 + M, 1 - M, by rw [add_mul, one_mul, mul_sub M, mul_one, hm]; abel,
        by rw [sub_mul, one_mul, mul_add M, mul_one, hm]; abel⟩
      have hy : (1 + M) * g.val = g.val * (1 + M) := congrArg Units.val (h y)
      rw [add_mul, mul_add, one_mul, mul_one] at hy
      exact (add_left_cancel hy).symm
    apply (iff X).mpr
    apply scalar
    · apply comm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,A]
    · apply comm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,B]
