import OMAStatements.S_mo_222561
import Mathlib

/-!
Expand the isogeny identities and factor each invariant as a power of
the prime times a product of small units and factors congruent to one.
Cancellation of the displayed power gives exactness.
-/

open OMA.S_mo_222561 in
theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  have c (a b : ℤ) : c4E2 a b = 16 * (a*a + 12*b) := by
    unfold c4E2 c4E1
    ring
  have d (a b : ℤ) : discE2 a b = 256*b*(a*a-4*b)*(a*a-4*b) := by
    unfold discE2 discE1
    ring
  constructor
  · refine ⟨?_, c, d, ?_⟩
    · intro a b x y h
      rw [show y * (x*x-b) * (y * (x*x-b)) = y*y*((x*x-b)*(x*x-b)) by ring, h]
      ring
    · intro a b
      rw [d, discE1]
      ring
  intro p hp h5
  let P : ℤ := p
  have pos : 5 ≤ P := by unfold P; exact_mod_cast h5
  have pn : P ≠ 0 := by omega
  have unit (m : ℤ) (hm : 0 < m) (hl : m < P) : ¬ P ∣ m :=
    fun h => hl.not_ge (Int.le_of_dvd hm h)
  have mul {x y : ℤ} (hx : ¬ P ∣ x) (hy : ¬ P ∣ y) : ¬ P ∣ x*y :=
    fun h => (hp.2 x y h).elim hx hy
  have u1 := unit 1 (by decide) (by omega)
  have u3 := unit 3 (by decide) (by omega)
  have u4 := unit 4 (by decide) (by omega)
  have u16 : ¬ P ∣ 16 := mul u4 u4
  have u256 : ¬ P ∣ 256 := mul u16 u16
  have val (k : ℕ) (x y : ℤ) (hy : ¬ P ∣ y) (e : x = P^k*y) : HasExactVal p k x := by
    subst x
    unfold HasExactVal
    change (↑(p^k) : ℤ) ∣ P^k*y ∧ ¬ (↑(p^(k+1)) : ℤ) ∣ P^k*y
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rintro ⟨z,hz⟩
    apply hy
    exact ⟨z, mul_left_cancel₀ (pow_ne_zero k pn) (hz.trans (mul_assoc _ _ _))⟩
  have aux (n : ℕ) (hn : 1 ≤ n) (m : ℤ) : ¬ P ∣ 1 + m*P^n := by
    intro h
    exact u1 ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self P (by omega : n ≠ 0)) m)).mp h)
  constructor
  · intro n hn
    have e : Int.ofNat (p^n) = P^n := Nat.cast_pow p n
    simp only [c, d, c4E1, discE1, e]
    have a := aux n hn (-4)
    refine ⟨val _ _ _ (mul u16 (aux n hn (-3))) ?_,
      val _ _ _ (mul u16 (aux n hn 12)) ?_, val _ _ _ (mul u16 a) ?_,
      val _ _ _ (mul u256 (mul a a)) ?_⟩ <;> ring
  constructor
  · intro n hn
    have e : Int.ofNat (p^(n+2)) = P^(n+2) := Nat.cast_pow p (n+2)
    simp only [c, d, c4E1, discE1, e, show Int.ofNat p = P from rfl]
    have a := aux n hn (-4)
    refine ⟨val _ _ _ (mul u16 (aux n hn (-3))) ?_,
      val _ _ _ (mul u16 (aux n hn 12)) ?_, val _ _ _ (mul u16 a) ?_,
      val _ _ _ (mul u256 (mul a a)) ?_⟩ <;> ring
  · have e : Int.ofNat (p^2) = P^2 := Nat.cast_pow p 2
    simp only [c, d, c4E1, discE1, e]
    have a : ¬ P ∣ -4 := by simpa using u4
    have b : ¬ P ∣ -3 := by simpa using u3
    refine ⟨val _ _ _ (mul u16 b) ?_, val _ _ _ (mul u16 (mul u3 u4)) ?_,
      val _ _ _ (mul u16 a) ?_, val _ _ _ (mul u256 (mul a a)) ?_⟩ <;> ring
