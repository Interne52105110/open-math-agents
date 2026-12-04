import OMAStatements.S_mo_111494
import Mathlib

/-!
The first nine conjuncts are direct computations (periodicity of sin and cos, constant
partial derivatives, the chain rule). For the last one: the flow from (0,0) at time 1/3
returns to the same point of the torus, which forces the translation by (v/3) to vanish;
then the flow from (0,1/2) at time 1/3 moves the torus point (0,1/2) to (1/3,1/2), so the
bijection would identify two distinct points.
-/

open OMA.S_mo_111494 in
theorem OMA.solution : type_of% @OMA.S_mo_111494.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold X
    fun_prop
  · intro p m n
    show (2 + Real.cos (2 * Real.pi * (p.2 + n)), (0:ℝ)) = (2 + Real.cos (2 * Real.pi * p.2), 0)
    rw [show 2 * Real.pi * (p.2 + n) = 2 * Real.pi * p.2 + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · intro p h
    have h1 := congrArg Prod.fst h
    change 2 + Real.cos (2 * Real.pi * p.2) = 0 at h1
    linarith [Real.neg_one_le_cos (2 * Real.pi * p.2)]
  · intro p
    show deriv (fun _ : ℝ => 2 + Real.cos (2 * Real.pi * p.2)) p.1
      + deriv (fun _ : ℝ => (0:ℝ)) p.2 = 0
    simp
  · unfold H
    fun_prop
  · intro p m n
    show Real.sin (2 * Real.pi * (p.2 + n)) / (2 * Real.pi)
      = Real.sin (2 * Real.pi * p.2) / (2 * Real.pi)
    rw [show 2 * Real.pi * (p.2 + n) = 2 * Real.pi * p.2 + n * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  · intro p
    constructor
    · show -(0:ℝ) = deriv (fun _ : ℝ => Real.sin (2 * Real.pi * p.2) / (2 * Real.pi)) p.1 + 0
      simp
    · have hi : HasDerivAt (fun y : ℝ => y * (2 * Real.pi)) (2 * Real.pi) p.2 :=
        hasDerivAt_mul_const _
      have hd : HasDerivAt (fun y : ℝ => Real.sin (y * (2 * Real.pi)) / (2 * Real.pi))
          (Real.cos (p.2 * (2 * Real.pi)) * (2 * Real.pi) / (2 * Real.pi)) p.2 :=
        ((Real.hasDerivAt_sin (p.2 * (2 * Real.pi))).comp p.2 hi).div_const _
      have hfun : (fun y => H (p.1, y))
          = (fun y : ℝ => Real.sin (y * (2 * Real.pi)) / (2 * Real.pi)) := by
        funext y
        show Real.sin (2 * Real.pi * y) / (2 * Real.pi) = _
        rw [mul_comm (2 * Real.pi) y]
      rw [hfun, hd.deriv, mul_div_assoc, div_self (by positivity), mul_one]
      show 2 + Real.cos (2 * Real.pi * p.2) = _
      rw [mul_comm (2 * Real.pi) p.2]
      ring
  · intro p
    simp [F]
  · intro p t
    have h1 : HasDerivAt (fun s : ℝ => p.1 + s * (2 + Real.cos (2 * Real.pi * p.2)))
        (2 + Real.cos (2 * Real.pi * p.2)) t :=
      (hasDerivAt_mul_const _).const_add p.1
    exact h1.prodMk (hasDerivAt_const t p.2)
  · rintro ⟨φ, v, h⟩
    have h1 := h (1/3) (0, 0)
    have h2 := h (1/3) (0, 1/2)
    have hF1 : F (1/3) (0, 0) = (1, 0) := by
      show ((0:ℝ) + 1/3 * (2 + Real.cos (2 * Real.pi * 0)), (0:ℝ)) = ((1:ℝ), (0:ℝ))
      rw [mul_zero, Real.cos_zero]
      norm_num
    have hF2 : F (1/3) (0, 1/2) = (1/3, 1/2) := by
      show ((0:ℝ) + 1/3 * (2 + Real.cos (2 * Real.pi * (1/2))), (1/2:ℝ)) = ((1/3:ℝ), (1/2:ℝ))
      rw [show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi]
      norm_num
    have hp1 : project (1, 0) = project (0, 0) := by
      show (((1:ℝ) : AddCircle (1:ℝ)), ((0:ℝ) : AddCircle (1:ℝ)))
        = (((0:ℝ) : AddCircle (1:ℝ)), ((0:ℝ) : AddCircle (1:ℝ)))
      rw [AddCircle.coe_period]
      rfl
    rw [hF1, hp1] at h1
    have hw : project (1/3 * v.1, 1/3 * v.2) = 0 :=
      add_left_cancel (h1.symm.trans (add_zero _).symm)
    rw [hF2, hw, add_zero] at h2
    have h3 := congrArg Prod.fst (φ.injective h2)
    change ((1/3:ℝ) : AddCircle (1:ℝ)) = ((0:ℝ) : AddCircle (1:ℝ)) at h3
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (h3.trans (AddCircle.coe_zero (1:ℝ)))
    rw [zsmul_eq_mul, mul_one] at hn
    have h4 : ((3 * n : ℤ) : ℝ) = 1 := by
      push_cast
      rw [hn]
      norm_num
    have h5 : 3 * n = 1 := by exact_mod_cast h4
    omega
