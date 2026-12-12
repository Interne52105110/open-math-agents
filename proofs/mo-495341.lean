import OMAStatements.S_mo_495341
import Mathlib

/-!
Disproof: for `d = -1` the gluing condition forces every coefficient of both
polynomials to vanish (use `n = i + 1` for the first and `n = -i` for the second),
so `GlobalSections k (-1)` is a subsingleton, hence not nontrivial.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k, _, h⟩
  have hzero : ∀ p q : Polynomial k,
      (∀ n : ℤ, (if 0 ≤ n + (-1) then p.coeff (n + (-1)).toNat else 0) =
        (if n ≤ 0 then q.coeff (-n).toNat else 0)) → p = 0 ∧ q = 0 := by
    intro p q hpq
    refine ⟨?_, ?_⟩
    · ext i
      have hi := hpq ((i : ℤ) + 1)
      have h1 : (0 : ℤ) ≤ (i : ℤ) + 1 + (-1) := by omega
      have h2 : ¬ ((i : ℤ) + 1 ≤ 0) := by omega
      have h3 : ((i : ℤ) + 1 + (-1)).toNat = i := by omega
      rw [if_pos h1, if_neg h2, h3] at hi
      rw [hi, Polynomial.coeff_zero]
    · ext i
      have hi := hpq (-(i : ℤ))
      have h1 : ¬ ((0 : ℤ) ≤ -(i : ℤ) + (-1)) := by omega
      have h2 : -(i : ℤ) ≤ 0 := by omega
      have h3 : (-(-(i : ℤ))).toNat = i := by omega
      rw [if_neg h1, if_pos h2, h3] at hi
      rw [← hi, Polynomial.coeff_zero]
  have key : ∀ x y : OMA.S_mo_495341.GlobalSections k (-1), x = y := by
    rintro ⟨⟨p, q⟩, hx⟩ ⟨⟨p', q'⟩, hy⟩
    obtain ⟨rfl, rfl⟩ := hzero p q hx
    obtain ⟨rfl, rfl⟩ := hzero p' q' hy
    rfl
  obtain ⟨x, y, hxy⟩ := (h (-1)).exists_pair_ne
  exact hxy (key x y)
