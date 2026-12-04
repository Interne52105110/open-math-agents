import OMAStatements.S_mo_489829
import Mathlib

/-!
(⇐) By induction, the chain product from a to b telescopes to p b / p a, so a closed chain gives 1.
(⇒) Fix a₀ and take p b = r a₀ b. The two triangles a₀ → a → b → a₀ and a₀ → b → a → a₀ have
products u, w ≤ 1 with u * w = 1 (by reversibility), hence u = 1, which gives r a b = p b / p a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489829.main := by
  intro A _ r h1 h2
  constructor
  · intro h
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    refine ⟨fun b => r a₀ b, fun b => h1 a₀ b, fun a b => ?_⟩
    have hu := h a₀ [a, b]
    have hw := h a₀ [b, a]
    simp only [OMA.S_mo_489829.chain] at hu hw
    have hupos : 0 < r a₀ a * (r a b * r b a₀) := mul_pos (h1 a₀ a) (mul_pos (h1 a b) (h1 b a₀))
    have huw : (r a₀ a * (r a b * r b a₀)) * (r a₀ b * (r b a * r a a₀)) = 1 := by
      linear_combination (r a b * r b a) * (r b a₀ * r a₀ b) * h2 a₀ a
        + (r b a₀ * r a₀ b) * h2 a b + h2 b a₀
    have hu1 : r a₀ a * (r a b * r b a₀) = 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hw hupos.le]
    show r a b = r a₀ b / r a₀ a
    rw [eq_div_iff (h1 a₀ a).ne']
    linear_combination r a₀ b * hu1 - (r a₀ a * r a b) * h2 b a₀
  · rintro ⟨p, hp, hr⟩ a xs
    have key : ∀ (xs : List A) (a b : A), OMA.S_mo_489829.chain r a xs b = p b / p a := by
      intro xs
      induction xs with
      | nil =>
        intro a b
        rw [OMA.S_mo_489829.chain, hr]
      | cons x xs ih =>
        intro a b
        rw [OMA.S_mo_489829.chain, ih, hr]
        linear_combination (p b / p a) * mul_inv_cancel₀ (hp x).ne'
    exact (key xs a a).trans_le (div_self (hp a).ne').le
