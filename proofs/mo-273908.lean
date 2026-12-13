import OMAStatements.S_mo_273908
import Mathlib

/-!
Differentiate the squared norm along an affine line before applying the
power rule. For the converse geometric claim test the perpendicular residual.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273908.main := by
  constructor
  · intro E _ _ n p A B hn hp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hd : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A)
    have h := hd.norm_sq.const_add (n : ℝ)
    have hr := (h.rpow_const (p := p / 2) (Or.inl (by
      positivity))).const_mul (1 / p)
    simp only [zero_smul, add_zero] at hr
    have e : 1 / p * ((2 * inner ℝ A B) * (p / 2) *
        ((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1)) =
        ((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B := by
      linear_combination (((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B) *
        (mul_inv_cancel₀ hp.ne')
    rw [← e]
    exact hr
  · intro E _ _ x w hx
    constructor
    · intro h
      let v := w - inner ℝ w x • x
      have hv : inner ℝ x v = 0 := by
        dsimp [v]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hx, one_pow, mul_one, real_inner_comm, sub_self]
      have hw : inner ℝ v v = 0 := by
        change inner ℝ (w - inner ℝ w x • x) v = 0
        rw [inner_sub_left, real_inner_smul_left, h v hv, hv, mul_zero, sub_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)
    · intro h v hv
      rw [h, real_inner_smul_left, hv, mul_zero]
