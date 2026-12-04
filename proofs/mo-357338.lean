import OMAStatements.S_mo_357338
import Mathlib

/-!
Since x and y are coprime, exactly one of x, y, x+y is even. Then 2 divides t^n, hence t, hence
2^n divides the product; the other two factors are odd, hence coprime to 2^n, so 2^n divides the
even factor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357338.main := by
  intro x y t n _ hxy h
  have key : ∀ u v w : ℤ, u * (v * w) = t ^ n → v % 2 = 1 → w % 2 = 1 → u % 2 = 0 →
      (2 : ℤ) ^ n ∣ u := by
    intro u v w huvw hv hw hu
    have ht : (2 : ℤ) ∣ t ^ n := by
      rw [← huvw]
      exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero hu) _
    have h2t : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow ht
    have h2n : (2 : ℤ) ^ n ∣ u * (v * w) := by
      rw [huvw]
      exact pow_dvd_pow_of_dvd h2t n
    have hcv : IsCoprime (2 : ℤ) v := ⟨-(v / 2), 1, by omega⟩
    have hcw : IsCoprime (2 : ℤ) w := ⟨-(w / 2), 1, by omega⟩
    exact (hcv.mul_right hcw).pow_left.dvd_of_dvd_mul_right h2n
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · exfalso
    obtain ⟨a, b, hab⟩ := hxy
    have h2 : (2 : ℤ) ∣ a * x + b * y :=
      dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hx) a)
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hy) b)
    rw [hab] at h2
    omega
  · left
    exact ⟨key x y (x + y) (by rw [← h]; ring) hy (by omega) hx, by omega, by omega⟩
  · right; left
    exact ⟨key y x (x + y) (by rw [← h]; ring) hx (by omega) hy, by omega, by omega⟩
  · right; right
    exact ⟨key (x + y) x y (by rw [← h]; ring) hx hy (by omega), by omega, by omega⟩
