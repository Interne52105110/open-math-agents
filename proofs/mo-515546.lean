import OMAStatements.S_mo_515546
import Mathlib

/-!
k divides n! + k, and the least prime factor of k divides primorial n + k; in both cases the
divisor is at least 2 and strictly smaller than the number, so the number is not prime.
-/

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h2, hkn⟩ := hk
  constructor
  · intro hp
    have hd : k ∣ n.factorial + k := Nat.dvd_add (Nat.dvd_factorial (by omega) hkn) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd k hd with h | h
    · omega
    · have := Nat.factorial_pos n
      omega
  · intro hp
    have hmp : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hle : k.minFac ≤ k := Nat.minFac_le (by omega)
    have hd : k.minFac ∣ primorial n + k :=
      Nat.dvd_add ((hmp.dvd_primorial_iff).2 (by omega)) (Nat.minFac_dvd k)
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact hmp.one_lt.ne' h
    · have := primorial_pos n
      omega
