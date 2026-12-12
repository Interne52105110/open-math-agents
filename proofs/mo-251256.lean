import OMAStatements.S_mo_251256
import Mathlib

/-!
Bound the norms by a shifted real p-series using positivity of the eigenvalues.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hl hs
  have hd' : (0 : ℝ) < d := by positivity
  have hp : (2 : ℝ) / d * -s.re < -1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd']
    linarith
  have hu := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  suffices h : Summable (fun n => ‖(lam n : ℂ) ^ (-s)‖) from ⟨h, h.of_norm⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hu.mul_left (c ^ (-s.re)))
  intro n
  have hpos : 0 < c * ((n + 1 : ℝ) ^ ((2 : ℝ) / d)) := by positivity
  simp only [Nat.cast_add, Nat.cast_one, Complex.norm_cpow_eq_rpow_re_of_pos
    (hpos.trans_le (hl n)), Complex.neg_re]
  rw [Real.rpow_mul (by positivity), ← Real.mul_rpow hc.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hpos (hl n) (by linarith)
