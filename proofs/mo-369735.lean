import OMAStatements.S_mo_369735
import Mathlib

/-!
The sum of the first `k` odd numbers is `k*k`, so `alg n` is the greatest `k ≤ n` with `k*k ≤ n`, which is
`Nat.sqrt n`. For the second part, `√(n*100^d) = √n * 10^d` and the floor of the real square root of a
natural number is its integer square root.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  have hodd : ∀ k, OMA.S_mo_369735.oddSum k = k * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold OMA.S_mo_369735.oddSum at ih ⊢
      rw [Finset.sum_range_succ, ih]
      ring
  refine ⟨fun n => ?_, fun n d => ?_⟩
  · unfold OMA.S_mo_369735.alg
    apply le_antisymm
    · have h0 : OMA.S_mo_369735.oddSum 0 ≤ n := by
        rw [hodd, Nat.mul_zero]
        exact Nat.zero_le n
      have hs : OMA.S_mo_369735.oddSum
          (Nat.findGreatest (fun k => OMA.S_mo_369735.oddSum k ≤ n) n) ≤ n :=
        Nat.findGreatest_spec (P := fun k => OMA.S_mo_369735.oddSum k ≤ n) (Nat.zero_le n) h0
      rw [hodd] at hs
      exact Nat.le_sqrt.2 hs
    · refine Nat.le_findGreatest (Nat.sqrt_le_self n) ?_
      rw [hodd]
      exact Nat.sqrt_le n
  · have h1 : Real.sqrt (n : ℝ) * 10 ^ d = Real.sqrt ((n * 100 ^ d : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        show (100 : ℝ) ^ d = ((10 : ℝ) ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (pow_nonneg (by norm_num) d)]
    rw [h1, Real.nat_floor_real_sqrt_eq_nat_sqrt]
