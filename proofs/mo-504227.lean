import OMAStatements.S_mo_504227
import Mathlib

/-!
The hypothesis holds with L y v = m y v = exp (y + v): then EL L y v a = exp (y + v) * (a + v - 1).
The conclusion fails: if φ is 1-periodic with derivative 1 everywhere, then φ x - x is constant,
so φ 1 - 1 = φ 0, contradicting φ 1 = φ 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504227.main) := by
  intro h
  have hA : ∀ c : ℝ, (deriv fun w : ℝ => Real.exp (c + w)) = fun w => Real.exp (c + w) := by
    intro c
    funext w
    have h1 := ((hasDerivAt_id' w).const_add c).exp
    rw [mul_one] at h1
    exact h1.deriv
  have hB : ∀ c : ℝ, (deriv fun z : ℝ => Real.exp (z + c)) = fun z => Real.exp (z + c) := by
    intro c
    funext z
    have h1 := ((hasDerivAt_id' z).add_const c).exp
    rw [mul_one] at h1
    exact h1.deriv
  have key : ∃ φ : ℝ → ℝ, Function.Periodic φ 1 ∧ ∀ x, HasDerivAt φ 1 x := by
    apply h
    refine ⟨fun y v => Real.exp (y + v), ?_, fun y v => Real.exp (y + v),
      fun y v a => ⟨Real.exp_ne_zero _, ?_⟩⟩
    · exact Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd)
    · show deriv (fun z => deriv (fun w => Real.exp (z + w)) v) y * v
          + deriv (fun w => deriv (fun w' => Real.exp (y + w')) w) v * a
          - deriv (fun z => Real.exp (z + v)) y = Real.exp (y + v) * (a + v - 1)
      simp only [hA, hB]
      ring
  obtain ⟨φ, hper, hφ⟩ := key
  have hψ : ∀ x, HasDerivAt (fun x => φ x - x) 0 x := fun x => by
    have h2 := (hφ x).sub (hasDerivAt_id' x)
    rwa [sub_self] at h2
  have hc : φ 1 - 1 = φ 0 - 0 :=
    is_const_of_deriv_eq_zero (fun x => (hψ x).differentiableAt) (fun x => (hψ x).deriv) 1 0
  have hp := hper 0
  rw [zero_add] at hp
  linarith
