import OMAStatements.S_mo_351457
import Mathlib

/-!
Finite check. The sum of remainders is rewritten as a structural recursion on the upper
bound, primality below `2162` as trial division by numbers below `47` (via `minFac`), and the
resulting bounded statement over `p < 2162` is checked by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  have hS : ∀ p n : ℕ, ∑ k ∈ Finset.Icc 1 n, p % k =
      Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + p % (k + 1)) n := by
    intro p n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      exact congrArg (· + p % (n + 1)) ih
  have hprime : ∀ p < 2162, Nat.Prime p ↔ (2 ≤ p ∧ ∀ m < 47, 2 ≤ m → m < p → ¬ m ∣ p) := by
    intro p hp
    rw [Nat.prime_def_lt']
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, fun m _ hm2 hmp => h m hm2 hmp⟩
    · rintro ⟨h2, h⟩
      refine ⟨h2, fun m hm2 hmp hdvd => ?_⟩
      have hnp : ¬ Nat.Prime p := fun hpp => by
        rcases (Nat.dvd_prime hpp).mp hdvd with h' | h' <;> omega
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hmf : 2 ≤ Nat.minFac p := (Nat.minFac_prime (by omega)).two_le
      have hlt : Nat.minFac p < 47 := by nlinarith
      exact h _ hlt hmf (by nlinarith) (Nat.minFac_dvd p)
  have key : ∀ p < 2162,
      ((2 ≤ p ∧ ∀ m < 47, 2 ≤ m → m < p → ¬ m ∣ p) ∧
        1 < Nat.gcd p (Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + p % (k + 1)) p)) ↔
      (p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 2161) := by
    decide +kernel
  intro p hp
  have hp' : p < 2162 := by omega
  simp only [OMA.S_mo_351457.S, hS, hprime p hp', Finset.mem_insert, Finset.mem_singleton]
  exact key p hp'
