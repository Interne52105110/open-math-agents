import OMAStatements.S_mo_462247
import Mathlib

/-!
Both binomials are central binomial coefficients, so the first identity is
`Nat.succ_mul_centralBinom_succ`; the second is its square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h1 : (n+1) * Nat.choose (2*(n+1)) (n+1) = 2*(2*n+1)*Nat.choose (2*n) n :=
    Nat.succ_mul_centralBinom_succ n
  refine ⟨h1, ?_⟩
  calc (n+1)^2 * (Nat.choose (2*(n+1)) (n+1))^2
      = ((n+1) * Nat.choose (2*(n+1)) (n+1))^2 := by ring
    _ = (2*(2*n+1)*Nat.choose (2*n) n)^2 := by rw [h1]
    _ = 4*(2*n+1)^2*(Nat.choose (2*n) n)^2 := by ring
