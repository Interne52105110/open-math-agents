import OMAStatements.S_mo_164682
import Mathlib

/-!
Parity forces the two outer bases to be odd. Divisibility by four then detects the middle base, and the six genera are finite computations.
-/

open OMA.S_mo_164682 in
theorem OMA.solution : type_of% @OMA.S_mo_164682.main := by
  intro p α t a b c hn he ht hd
  have pow (x : ℤ) : 2 ∣ x^(p+1) ↔ 2 ∣ x :=
    (Int.prime_two.dvd_pow_iff_dvd (Nat.succ_ne_zero p))
  have hm : (2 : ℤ) ∣ 2^(α+1)*b^(p+1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have ha : ¬ 2 ∣ a := by
    intro h
    have := (pow a).mpr h
    exact hn ⟨h,(pow c).mp (by omega)⟩
  have hc : ¬ 2 ∣ c := by
    intro h
    have := (pow c).mpr h
    exact hn ⟨(pow a).mp (by omega),h⟩
  have eq : t = 5 ↔ α = 0 ∧ ¬ 2 ∣ a*b*c := by
    rw [Int.prime_two.dvd_mul,Int.prime_two.dvd_mul]
    cases α with
    | zero =>
      rw [pow_one] at hd
      have := pow b
      omega
    | succ k =>
      have h4 : (4 : ℤ) ∣ 2^(k.succ+1)*b^(p+1) := by
        apply dvd_mul_of_dvd_left
        exact pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ k.succ+1)
      have := hd.mpr h4
      omega
  refine ⟨eq,?_⟩
  rw [← eq]
  constructor
  · rintro ⟨u,hu,hg⟩
    by_contra h
    have : u ≤ 3 := by omega
    interval_cases u <;> revert hg <;> decide
  · rintro rfl
    exact ⟨5,le_rfl,by decide⟩
