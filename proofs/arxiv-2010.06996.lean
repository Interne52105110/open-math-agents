import OMAStatements.S_arxiv_2010_06996
import Mathlib

/-!
Both sides share the constant factor, so it is enough to compare the quotient of spectral
factors with the quotient of the two Cartan-Drinfeld values. The Cartan entry is 2, 0, -1, or
(with r = 1) -2 or -3; in each case the definition unfolds to an explicit product and the common
factors cancel in the commutative group of units.
-/

open OMA.S_arxiv_2010_06996 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996.main := by
  intro n i C r q a hi _ hC hr1 _
  funext j
  have key : ∀ c : ℤ, (c = 2 ∨ c = 0 ∨ c = -1 ∨ ((c = -2 ∨ c = -3) ∧ r = 1)) →
      spectral q a (-(r * c)) / spectral q a (r * c) =
        cartanDrinfeld q a r c (-r) / cartanDrinfeld q a r c r := by
    intro c hc
    rcases hc with rfl | rfl | rfl | ⟨rfl | rfl, rfl⟩
    · have h1 : cartanDrinfeld q a r 2 (-r) = spectral q a (-r - r) * spectral q a (-r + r) :=
        if_pos rfl
      have h2 : cartanDrinfeld q a r 2 r = spectral q a (r - r) * spectral q a (r + r) :=
        if_pos rfl
      have e1 : -r - r = -(r * 2) := by ring
      have e2 : -r + r = 0 := neg_add_cancel r
      have e3 : r - r = 0 := sub_self r
      have e4 : r + r = r * 2 := by ring
      rw [h1, h2, e1, e2, e3, e4, mul_comm (spectral q a 0), mul_div_mul_right_eq_div]
    · have h : ∀ e : ℤ, cartanDrinfeld q a r 0 e = 1 := fun e =>
        (if_neg (by decide)).trans ((if_neg (by decide)).trans
          ((if_neg (by decide)).trans (if_neg (by decide))))
      rw [h, h, mul_zero, neg_zero, div_self', div_self']
    · have h : ∀ e : ℤ, cartanDrinfeld q a r (-1) e = (spectral q a e)⁻¹ := fun e =>
        (if_neg (by decide)).trans (if_pos rfl)
      rw [h, h, inv_div_inv, mul_neg_one, neg_neg]
    · have h1 : cartanDrinfeld q a 1 (-2) (-1) = (spectral q a (-2) * spectral q a 0)⁻¹ :=
        (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
      have h2 : cartanDrinfeld q a 1 (-2) 1 = (spectral q a 0 * spectral q a 2)⁻¹ :=
        (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
      show spectral q a 2 / spectral q a (-2) = _
      rw [h1, h2, inv_div_inv, mul_comm (spectral q a (-2)), mul_div_mul_left_eq_div]
    · have h1 : cartanDrinfeld q a 1 (-3) (-1) =
          (spectral q a (-3) * spectral q a (-1) * spectral q a 1)⁻¹ :=
        (if_neg (by decide)).trans ((if_neg (by decide)).trans
          ((if_neg (by decide)).trans (if_pos rfl)))
      have h2 : cartanDrinfeld q a 1 (-3) 1 =
          (spectral q a (-1) * spectral q a 1 * spectral q a 3)⁻¹ :=
        (if_neg (by decide)).trans ((if_neg (by decide)).trans
          ((if_neg (by decide)).trans (if_pos rfl)))
      show spectral q a 3 / spectral q a (-3) = _
      rw [h1, h2, inv_div_inv, mul_assoc (spectral q a (-3)),
        mul_comm (spectral q a (-1) * spectral q a 1) (spectral q a 3),
        mul_div_mul_right_eq_div]
  have hj : C j = 2 ∨ C j = 0 ∨ C j = -1 ∨ ((C j = -2 ∨ C j = -3) ∧ r = 1) := by
    by_cases h : j = i
    · left
      rw [h, hi]
    · rcases hC j h with h0 | h1 | h2 | h3
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr ⟨Or.inl h2, hr1 j (Or.inl h2)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Or.inr h3, hr1 j (Or.inr h3)⟩))
  unfold OMA.S_arxiv_2010_06996.rootMonomial
  rw [key (C j) hj]
