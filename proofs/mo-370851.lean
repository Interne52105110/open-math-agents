import OMAStatements.S_mo_370851
import Mathlib

/-!
Testing the equivalence at `(0, 0, 1)` gives `c = f = 0`, and then the determinant is
`k * (a * e - b * d)`. Testing at `(1, i, 0)` gives `a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2` and
`a * b + d * e = 0`, hence
`((a + e) ^ 2 + (d - b) ^ 2) * ((a - e) ^ 2 + (d + b) ^ 2) = 0`, which yields the two cases.
In both cases the quadratic form is `(a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2)`, which gives the
similarity identity and the converse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370851.main := by
  intro a b c d e f g h k hdet
  have key : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hp : p ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg q]
    have hq : q ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg q]
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp hp, (pow_eq_zero_iff two_ne_zero).mp hq⟩
  constructor
  · intro H
    have h0 := (H 0 0 1).mp (by simp)
    have hcf : c ^ 2 + f ^ 2 = 0 := by
      have h0' : ((c ^ 2 + f ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        linear_combination h0
      exact_mod_cast h0'
    obtain ⟨hc, hf⟩ := key c f hcf
    have h1 := (H 1 Complex.I 0).mp (by simp)
    have h2 : (⟨a ^ 2 - b ^ 2 + d ^ 2 - e ^ 2, 2 * (a * b + d * e)⟩ : ℂ) = 0 := by
      rw [Complex.mk_eq_add_mul_I]
      push_cast
      linear_combination h1 - ((b : ℂ) ^ 2 + (e : ℂ) ^ 2) * Complex.I_sq
    have hre : a ^ 2 - b ^ 2 + d ^ 2 - e ^ 2 = 0 := congrArg Complex.re h2
    have him : 2 * (a * b + d * e) = 0 := congrArg Complex.im h2
    have hk : k ≠ 0 := by
      rintro rfl
      apply hdet
      rw [hc, hf]
      ring
    have hae : a * e - b * d ≠ 0 := by
      intro h'
      apply hdet
      rw [hc, hf]
      linear_combination k * h'
    have hS : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2 := by linarith
    have hP : a * b + d * e = 0 := by linarith
    have hprod : ((a + e) ^ 2 + (d - b) ^ 2) * ((a - e) ^ 2 + (d + b) ^ 2) = 0 := by
      linear_combination (a ^ 2 + d ^ 2 - b ^ 2 - e ^ 2) * hS + 4 * (a * b + d * e) * hP
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_contra hneg
      have h' : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.mp hneg) (by positivity)
      obtain ⟨ha, hb⟩ := key a b h'
      exact hae (by rw [ha, hb]; ring)
    have hpos : (a ^ 2 + b ^ 2) / k ^ 2 > 0 :=
      div_pos hab (lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk)))
    rcases mul_eq_zero.mp hprod with h' | h'
    · obtain ⟨h3, h4⟩ := key _ _ h'
      have he : e = -a := by linarith
      have hd : d = b := by linarith
      refine ⟨hc, hf, hk, hpos, Or.inr ⟨by linarith, hd⟩, fun u v U V => ?_⟩
      rw [he, hd]
      field_simp
      ring
    · obtain ⟨h3, h4⟩ := key _ _ h'
      have he : e = a := by linarith
      have hd : d = -b := by linarith
      refine ⟨hc, hf, hk, hpos, Or.inl ⟨by linarith, hd⟩, fun u v U V => ?_⟩
      rw [he, hd]
      field_simp
      ring
  · rintro ⟨hc, hf, -, -, hor, -⟩ x y z
    have hcC : (c : ℂ) = 0 := by rw [hc, Complex.ofReal_zero]
    have hfC : (f : ℂ) = 0 := by rw [hf, Complex.ofReal_zero]
    have hQ : ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * z) ^ 2 +
        ((d : ℂ) * x + (e : ℂ) * y + (f : ℂ) * z) ^ 2 =
        ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * (x ^ 2 + y ^ 2) ∧ a ^ 2 + b ^ 2 ≠ 0 := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he : e = a := h1.symm
        have heC : (e : ℂ) = (a : ℂ) := by rw [he]
        have hdC : (d : ℂ) = -(b : ℂ) := by rw [h2, Complex.ofReal_neg]
        refine ⟨by rw [hcC, hfC, hdC, heC]; ring, fun h3 => hdet ?_⟩
        rw [hc, hf, h2, he]
        linear_combination k * h3
      · have he : e = -a := by linarith
        have heC : (e : ℂ) = -(a : ℂ) := by rw [he, Complex.ofReal_neg]
        have hdC : (d : ℂ) = (b : ℂ) := by rw [h2]
        refine ⟨by rw [hcC, hfC, hdC, heC]; ring, fun h3 => hdet ?_⟩
        rw [hc, hf, h2, he]
        linear_combination (-k) * h3
    obtain ⟨hQ1, hne⟩ := hQ
    have hneC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne
    rw [hQ1]
    constructor
    · intro hxy
      rw [hxy, mul_zero]
    · intro hh
      exact (mul_eq_zero.mp hh).resolve_left hneC
