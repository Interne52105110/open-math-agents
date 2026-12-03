import OMAStatements.S_mo_78210
import Mathlib

/-!
The value of the square of the character is the square of the value, and a complex number squares
to one iff it is 1 or -1. Levels are nested (higher powers of the maximal ideal are smaller), so the
property of the square at level n is upward closed and equivalent to the character taking values
in {1, -1} at level n. The three claims then follow from the minimality of Nat.find.
-/

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  intro K _ _ _ _ χ hχ
  have hval : ∀ u, OMA.S_mo_78210.value (χ ^ 2) u = OMA.S_mo_78210.value χ u ^ 2 := by
    intro u
    unfold OMA.S_mo_78210.value
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  have hmono : ∀ m n u, m ≤ n → OMA.S_mo_78210.AtLevel (K := K) n u →
      OMA.S_mo_78210.AtLevel (K := K) m u := by
    intro m n u hmn hu
    unfold OMA.S_mo_78210.AtLevel at hu ⊢
    exact Ideal.pow_le_pow_right hmn hu
  have hPQ : ∀ n, (∀ u, OMA.S_mo_78210.AtLevel (K := K) n u →
      OMA.S_mo_78210.value (χ ^ 2) u = 1) ↔ (∀ u, OMA.S_mo_78210.AtLevel (K := K) n u →
      OMA.S_mo_78210.value χ u = 1 ∨ OMA.S_mo_78210.value χ u = -1) := by
    intro n
    simp only [hval, sq_eq_one_iff]
  have hN : ∀ u, OMA.S_mo_78210.AtLevel (K := K) (Nat.find hχ) u →
      OMA.S_mo_78210.value (χ ^ 2) u = 1 := by
    intro u hu
    rw [hval, Nat.find_spec hχ u hu, one_pow]
  have hsq : ∃ n, ∀ u, OMA.S_mo_78210.AtLevel (K := K) n u →
      OMA.S_mo_78210.value (χ ^ 2) u = 1 := ⟨Nat.find hχ, hN⟩
  have key : ∀ n, Nat.find hsq ≤ n ↔ (∀ u, OMA.S_mo_78210.AtLevel (K := K) n u →
      OMA.S_mo_78210.value χ u = 1 ∨ OMA.S_mo_78210.value χ u = -1) := by
    intro n
    rw [← hPQ]
    constructor
    · intro h u hu
      exact Nat.find_spec hsq u (hmono _ _ u h hu)
    · intro h
      exact Nat.find_min' hsq h
  refine ⟨hsq, Nat.find_min' hsq hN, key, ?_⟩
  constructor
  · intro h
    exact ⟨by omega, (key _).mp (by omega)⟩
  · rintro ⟨h0, h⟩
    have := (key _).mpr h
    omega
