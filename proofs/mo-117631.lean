import OMAStatements.S_mo_117631
import Mathlib

/-!
Use injectivity to reflect stabilizers. The orbit average is a convex combination and left multiplication permutes its summands.
-/

theorem OMA.solution : type_of% @OMA.S_mo_117631.main := by
  constructor
  · intro G K M _ _ _ Φ eq inj g x
    rw [← eq, inj.eq_iff]
  · intro G V _ _ _ _ _ _ C hc stable x hx
    constructor
    · have hp : 0 < (Fintype.card G : ℝ) := by positivity
      have h := hc.centerMass_mem (t := Finset.univ) (w := fun _ : G => (1 : ℝ))
        (z := fun g => g • x) (fun _ _ => zero_le_one) (by simpa using hp)
        (fun g _ => stable g x hx)
      simpa [Finset.centerMass] using h
    · intro h
      rw [smul_comm h, Finset.smul_sum]
      simp_rw [← mul_smul]
      exact congrArg (fun y : V => (Fintype.card G : ℝ)⁻¹ • y)
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • x))