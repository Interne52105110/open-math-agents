import OMAStatements.S_mo_483660
import Mathlib

/-!
The real part is cyclic, and the norm is multiplicative. A unit acting
trivially commutes with the first two imaginary basis elements, forcing
all three imaginary components to vanish.
-/

open Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · have cyc (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
        rw [re_mul, re_mul]
        ring
      rw [cyc, ← mul_assoc, Quaternion.star_mul_self, hq, coe_one, one_mul, hv]
    · rw [map_mul, map_mul, normSq_star, hq, one_mul, mul_one]
  · intro a b v
    simp only [star_mul, mul_assoc]
  · intro q v w c
    exact ⟨by rw [mul_add, add_mul], by rw [mul_smul_comm, smul_mul_assoc]⟩
  · intro q hq
    constructor
    · intro h
      have comm (v : Quaternion ℝ) (hv : v.re = 0) : q * v = v * q := by
        have e := congrArg (· * q) (h v hv)
        rwa [mul_assoc (q * v), Quaternion.star_mul_self, hq, coe_one, mul_one] at e
      have i := comm ⟨0, 1, 0, 0⟩ rfl
      have j := comm ⟨0, 0, 1, 0⟩ rfl
      have a := (imK_mul q ⟨0, 0, 1, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ => x.imK) j).trans (imK_mul _ _))
      have b := (imK_mul q ⟨0, 1, 0, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ => x.imK) i).trans (imK_mul _ _))
      have c := (imJ_mul q ⟨0, 1, 0, 0⟩).symm.trans
        ((congrArg (fun x : Quaternion ℝ => x.imJ) i).trans (imJ_mul _ _))
      dsimp only at a b c
      have hi : q.imI = 0 := by linarith
      have hj : q.imJ = 0 := by linarith
      have hk : q.imK = 0 := by linarith
      rw [normSq_def', hi, hj, hk] at hq
      have hr : q.re = 1 ∨ q.re = -1 := by
        apply eq_or_eq_neg_of_sq_eq_sq
        linarith
      rcases hr with hr | hr
      · left
        ext <;> simp [*]
      · right
        ext <;> simp [*]
    · rintro (rfl | rfl) v _ <;> simp
