import OMAStatements.S_mo_425884
import Mathlib

/-!
Every conjunct is elementary: the cocycle defect is a polynomial identity (`ring`), the
symmetry criterion follows by evaluating it at `n1 = (1, 0)`, `n2 = (0, 1)`, the dimension
statements are arithmetic of powers, the Riemann-Roch part is linear integer arithmetic, and
the theta coefficients are closed computations checked by kernel evaluation.
-/

open OMA.S_mo_425884 in
theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  have key : ∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
      thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
        thetaExp d ω11 ω12 ω21 ω22 z n1 -
        thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
        2 * d * dot2 n2 m1 =
      d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
    intro d ω11 ω12 ω21 ω22 z m1 n1 n2
    simp only [thetaExp, latticeShift, bilin2, dot2]
    ring
  refine ⟨⟨key, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d ω11 ω12 ω21 ω22 hd
    constructor
    · intro h
      have h1 : d * (ω12 - ω21) * ((1 : Rat) * 1 - 0 * 0) = 0 :=
        (key d ω11 ω12 ω21 ω22 (0, 0) (0, 0) (1, 0) (0, 1)).symm.trans
          (h (0, 0) (0, 0) (1, 0) (0, 1))
      have h2 : d * (ω12 - ω21) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hd
      · exact sub_eq_zero.mp h3
    · intro h z m1 n1 n2
      rw [key, h]
      ring
  · intro g
    exact one_pow g
  · intro d g hd hg
    calc 3 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ g := Nat.pow_le_pow_right (by omega) hg
  · decide
  · decide
  · intro ell sp g h
    exact ⟨by omega, ⟨fun h1 => by omega, fun h1 => by omega⟩⟩
  · decide +kernel
