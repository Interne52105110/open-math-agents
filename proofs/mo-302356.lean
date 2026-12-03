import OMAStatements.S_mo_302356
import Mathlib

/-!
Take for `f` a smooth bump with `f ≥ 0` and `f 0 = 1`. If `g` is a test function with
`g - g'' = f`, then `h = (g - g') exp` has derivative `f exp ≥ 0`, so `h` is monotone; it vanishes
outside a compact set, hence on a whole interval around `0`, so `h' 0 = 0`, while `h' 0 = f 0 = 1`.
Applying this to `g = P (P f)` refutes the existence of `P`.
-/

open OMA.S_mo_302356 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ x, g x - deriv (deriv g) x = φ x) → False := by
    intro g hg hgs hgx
    obtain ⟨hg1, hg'⟩ := contDiff_infty_iff_deriv.1 hg
    have hg2 : Differentiable ℝ (deriv g) := (contDiff_infty_iff_deriv.1 hg').1
    have hd : ∀ x, HasDerivAt (fun y => (g y - deriv g y) * Real.exp y) (φ x * Real.exp x) x := by
      intro x
      have := ((hg1 x).hasDerivAt.sub (hg2 x).hasDerivAt).mul (Real.hasDerivAt_exp x)
      have e : φ x * Real.exp x = (deriv g x - deriv (deriv g) x) * Real.exp x +
          (g x - deriv g x) * Real.exp x := by
        linear_combination (-Real.exp x) * hgx x
      rw [e]
      exact this
    have hmono : Monotone (fun y => (g y - deriv g y) * Real.exp y) :=
      monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => by
        rw [(hd x).deriv]
        exact mul_nonneg φ.nonneg (Real.exp_pos x).le)
    obtain ⟨R1, hR1, hR1'⟩ := hgs.exists_pos_le_norm
    obtain ⟨R2, -, hR2'⟩ := hgs.deriv.exists_pos_le_norm
    have hR : 0 < max R1 R2 := lt_max_of_lt_left hR1
    have hz : ∀ y, max R1 R2 ≤ |y| → (g y - deriv g y) * Real.exp y = 0 := by
      intro y hy
      rw [hR1' y (by rw [Real.norm_eq_abs]; exact (le_max_left _ _).trans hy),
        hR2' y (by rw [Real.norm_eq_abs]; exact (le_max_right _ _).trans hy), sub_self, zero_mul]
    have hzero : ∀ y ∈ Set.Icc (-max R1 R2) (max R1 R2), (g y - deriv g y) * Real.exp y = 0 :=
      fun y hy => le_antisymm
        ((hmono hy.2).trans (hz _ (by rw [abs_of_pos hR])).le)
        ((hz _ (by rw [abs_neg, abs_of_pos hR])).ge.trans (hmono hy.1))
    have hev : (fun y => (g y - deriv g y) * Real.exp y) =ᶠ[nhds 0] fun _ => 0 :=
      Filter.mem_of_superset (Icc_mem_nhds (by linarith) hR) hzero
    have h0 := (hd 0).deriv
    rw [hev.deriv_eq, deriv_const, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),
      Real.exp_zero] at h0
    norm_num at h0
  exact key _ (P (P ⟨φ, φ.contDiff, φ.hasCompactSupport⟩)).2.1
    (P (P ⟨φ, φ.contDiff, φ.hasCompactSupport⟩)).2.2 (fun x => hP _ x)
