import OMAStatements.S_mo_207423
import Mathlib

/-!
The quadratic form factors as `u ^ 2 + v ^ 2 = (v - I * u) * (v + I * u)`, which gives the
null directions. A line with direction `(d1, I * d1)` is the level set of `z1 + I * z2`, and one
with direction `(d1, -I * d1)` is the level set of `z1 - I * z2`; conversely these level sets are
lines through `(c, 0)` with directions `(1, I)` and `(1, -I)`.
-/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  have key : ∀ u v : ℂ, u ^ 2 + v ^ 2 = (v - I * u) * (v + I * u) := by
    intro u v
    linear_combination (u ^ 2) * I_sq
  refine ⟨?_, ?_⟩
  · intro u v _
    rw [key, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  · intro L
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨d1, d2⟩, hd, hnull, rfl⟩
      have h2 : (d2 - I * d1) * (d2 + I * d1) = 0 := by
        rw [← key]
        exact hnull
      rcases mul_eq_zero.1 h2 with h | h
      · have hd2 : d2 = I * d1 := by linear_combination h
        subst hd2
        have hd1 : d1 ≠ 0 := by
          rintro rfl
          apply hd
          rw [mul_zero]
        left
        refine ⟨p1 + I * p2, ?_⟩
        ext ⟨z1, z2⟩
        constructor
        · rintro ⟨t, ht⟩
          have h1 : z1 = p1 + t * d1 := congrArg Prod.fst ht
          have h2 : z2 = p2 + t * (I * d1) := congrArg Prod.snd ht
          show z1 + I * z2 = p1 + I * p2
          linear_combination h1 + I * h2 + t * d1 * I_sq
        · intro hz
          change z1 + I * z2 = p1 + I * p2 at hz
          refine ⟨(z1 - p1) / d1, Prod.ext ?_ ?_⟩
          · show z1 = p1 + (z1 - p1) / d1 * d1
            linear_combination (p1 - z1) * mul_inv_cancel₀ hd1
          · show z2 = p2 + (z1 - p1) / d1 * (I * d1)
            linear_combination (-I) * hz + (z2 - p2) * I_sq + I * (p1 - z1) * mul_inv_cancel₀ hd1
      · have hd2 : d2 = -(I * d1) := by linear_combination h
        subst hd2
        have hd1 : d1 ≠ 0 := by
          rintro rfl
          apply hd
          rw [mul_zero, neg_zero]
        right
        refine ⟨p1 - I * p2, ?_⟩
        ext ⟨z1, z2⟩
        constructor
        · rintro ⟨t, ht⟩
          have h1 : z1 = p1 + t * d1 := congrArg Prod.fst ht
          have h2 : z2 = p2 + t * -(I * d1) := congrArg Prod.snd ht
          show z1 - I * z2 = p1 - I * p2
          linear_combination h1 - I * h2 + t * d1 * I_sq
        · intro hz
          change z1 - I * z2 = p1 - I * p2 at hz
          refine ⟨(z1 - p1) / d1, Prod.ext ?_ ?_⟩
          · show z1 = p1 + (z1 - p1) / d1 * d1
            linear_combination (p1 - z1) * mul_inv_cancel₀ hd1
          · show z2 = p2 + (z1 - p1) / d1 * -(I * d1)
            linear_combination I * hz + (z2 - p2) * I_sq + I * (z1 - p1) * mul_inv_cancel₀ hd1
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · refine ⟨(c, 0), (1, I), ?_, ?_, ?_⟩
        · intro h
          exact one_ne_zero (congrArg Prod.fst h)
        · show (1 : ℂ) ^ 2 + I ^ 2 = 0
          linear_combination I_sq
        · ext ⟨z1, z2⟩
          constructor
          · intro hz
            change z1 + I * z2 = c at hz
            refine ⟨z1 - c, Prod.ext ?_ ?_⟩
            · show z1 = c + (z1 - c) * 1
              ring
            · show z2 = 0 + (z1 - c) * I
              linear_combination (-I) * hz + z2 * I_sq
          · rintro ⟨t, ht⟩
            have h1 : z1 = c + t * 1 := congrArg Prod.fst ht
            have h2 : z2 = 0 + t * I := congrArg Prod.snd ht
            show z1 + I * z2 = c
            linear_combination h1 + I * h2 + t * I_sq
      · refine ⟨(c, 0), (1, -I), ?_, ?_, ?_⟩
        · intro h
          exact one_ne_zero (congrArg Prod.fst h)
        · show (1 : ℂ) ^ 2 + (-I) ^ 2 = 0
          linear_combination I_sq
        · ext ⟨z1, z2⟩
          constructor
          · intro hz
            change z1 - I * z2 = c at hz
            refine ⟨z1 - c, Prod.ext ?_ ?_⟩
            · show z1 = c + (z1 - c) * 1
              ring
            · show z2 = 0 + (z1 - c) * -I
              linear_combination I * hz + z2 * I_sq
          · rintro ⟨t, ht⟩
            have h1 : z1 = c + t * 1 := congrArg Prod.fst ht
            have h2 : z2 = 0 + t * -I := congrArg Prod.snd ht
            show z1 - I * z2 = c
            linear_combination h1 - I * h2 + t * I_sq
