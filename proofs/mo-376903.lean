import OMAStatements.S_mo_376903
import Mathlib

/-!
Take `Φ = exp`: it is smooth, its derivative never vanishes and it has no zero. For `ε > 0` take
`Ψ = exp - ε / 2`: it is at constant distance `ε / 2 < ε` from `Φ`, its derivative never vanishes,
and it vanishes at `log (ε / 2)`. The zero set of `Φ` is empty and that of `Ψ` is not, so they are
not homeomorphic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, fun x => ?_, ?_, fun ε hε => ?_⟩
  · rw [Real.deriv_exp]
    exact (Real.exp_pos x).ne'
  · rintro ⟨x, hx⟩
    exact (Real.exp_pos x).ne' hx
  · have hd : ∀ x : ℝ, HasDerivAt (fun y => Real.exp y - ε / 2) (Real.exp x) x := fun x =>
      (Real.hasDerivAt_exp x).sub_const (ε / 2)
    have hz : Real.exp (Real.log (ε / 2)) - ε / 2 = 0 := by
      rw [Real.exp_log (by linarith), sub_self]
    refine ⟨fun y => Real.exp y - ε / 2, Real.contDiff_exp.sub contDiff_const, fun x => ?_,
      ⟨ε / 2, by linarith, by linarith, fun x => ?_⟩, ⟨Real.log (ε / 2), hz⟩, ?_⟩
    · rw [(hd x).deriv]
      exact (Real.exp_pos x).ne'
    · show dist (Real.exp x) (Real.exp x - ε / 2) = ε / 2
      rw [Real.dist_eq, show Real.exp x - (Real.exp x - ε / 2) = ε / 2 by ring,
        abs_of_pos (by linarith)]
    · rintro ⟨e⟩
      exact (Real.exp_pos _).ne' (e.symm ⟨Real.log (ε / 2), hz⟩).property
