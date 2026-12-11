import OMAStatements.S_mo_244329
import Mathlib

/-!
Parts 1-3 are direct computations: a binary form of degree `2g + 2` is homogeneous
of that degree, and a weighted scaling fixing a point with `(x, z) ≠ 0` up to the
sign `±1` forces `t = ±1`, so the parity of `g + 1` decides everything (char ≠ 2).
Part 4: in characteristic ≠ 2, 3 the elementary matrices are commutators
`[diag(2, 1/2), E(b)] = E(3b)`, so a multiplicative character kills them, and every
matrix of `SL_2` is a product of at most four elementary matrices.
-/

open OMA.S_mo_244329 in
theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  intro k _ _ h2
  have hom : ∀ (g : ℕ) (f : Fin (2 * g + 3) → k) (t x z : k),
      evalBinaryForm g f (t * x, t * z) = t ^ (2 * g + 2) * evalBinaryForm g f (x, z) := by
    intro g f t x z
    unfold evalBinaryForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 2 * g + 2 = (i : ℕ) + (2 * g + 2 - (i : ℕ)) := by
      have := i.2
      omega
    have ht : t ^ (2 * g + 2) = t ^ (i : ℕ) * t ^ (2 * g + 2 - (i : ℕ)) := by
      rw [← pow_add, ← hi]
    show f i * (t * x) ^ (i : ℕ) * (t * z) ^ (2 * g + 2 - (i : ℕ)) =
      t ^ (2 * g + 2) * (f i * x ^ (i : ℕ) * z ^ (2 * g + 2 - (i : ℕ)))
    rw [mul_pow, mul_pow, ht]
    ring
  have E1 : ∀ g : ℕ, Even g → (-1 : k) ^ (g + 1) = -1 := by
    intro g hg
    rw [pow_succ, hg.neg_one_pow, one_mul]
  have E2 : ∀ g : ℕ, Odd g → (-1 : k) ^ (g + 1) = 1 := fun g hg => hg.add_one.neg_one_pow
  have ne1 : (1 : k) ≠ -1 := fun h => h2 (by linear_combination h)
  have hm1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have mkW : ∀ (g : ℕ) (p q : k × k × k) (t : k), t ≠ 0 → q.1 = t * p.1 →
      q.2.1 = t * p.2.1 → q.2.2 = t ^ (g + 1) * p.2.2 → WProjEq g p q := by
    intro g p q t h0 h1 h2' h3
    unfold WProjEq
    exact ⟨t, h0, h1, h2', h3⟩
  have NW : ∀ (g : ℕ), Even g → ∀ (x z y t : k), (x ≠ 0 ∨ z ≠ 0) → y ≠ 0 →
      -1 * x + 0 * z = t * x → 0 * x + -1 * z = t * z → y = t ^ (g + 1) * y → False := by
    intro g hg x z y t hnz hy h1 h2' h3
    have ht : t = -1 := by
      rcases hnz with h | h
      · exact mul_right_cancel₀ h (by linear_combination -h1)
      · exact mul_right_cancel₀ h (by linear_combination -h2')
    rw [ht, E1 g hg] at h3
    have h0 : (2 : k) * y = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h0 with h | h
    · exact h2 h
    · exact hy h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g f
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hpq hp
      obtain ⟨t, ht, h1, h2', h3⟩ := hpq
      obtain ⟨hnz, hy⟩ := hp
      show (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧ q.2.2 ^ 2 = evalBinaryForm g f (q.1, q.2.1)
      rw [h1, h2', h3]
      refine ⟨?_, ?_⟩
      · rcases hnz with h | h
        · exact Or.inl (mul_ne_zero ht h)
        · exact Or.inr (mul_ne_zero ht h)
      · rw [hom, ← hy]
        ring
    · intro p hp
      obtain ⟨hnz, hy⟩ := hp
      show (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ (-p.2.2) ^ 2 = evalBinaryForm g f (p.1, p.2.1)
      refine ⟨hnz, ?_⟩
      rw [neg_sq]
      exact hy
    · rintro ⟨x, z, y⟩
      show (x, z, - -y) = (x, z, y)
      rw [neg_neg]
    · intro p hnz hy0 hW
      obtain ⟨t, -, h1, h2', h3⟩ := hW
      have h1' : p.1 = t * p.1 := h1
      have h2'' : p.2.1 = t * p.2.1 := h2'
      have h3' : -p.2.2 = t ^ (g + 1) * p.2.2 := h3
      have ht1 : t = 1 := by
        rcases hnz with h | h
        · exact mul_right_cancel₀ h (by linear_combination -h1')
        · exact mul_right_cancel₀ h (by linear_combination -h2'')
      rw [ht1, one_pow, one_mul] at h3'
      have h0 : (2 : k) * p.2.2 = 0 := by linear_combination -h3'
      rcases mul_eq_zero.mp h0 with h | h
      · exact h2 h
      · exact hy0 h
  · intro g f p
    rcases p with ⟨x, z⟩
    show evalBinaryForm g f (-x, -z) = evalBinaryForm g f (x, z)
    have e := hom g f (-1) x z
    have e1 : (-1 : k) ^ (2 * g + 2) = 1 := by
      rw [show 2 * g + 2 = 2 * (g + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [neg_one_mul, neg_one_mul, e1, one_mul] at e
    exact e
  · intro g
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro hg p
      refine mkW g _ _ (-1) hm1 ?_ ?_ ?_
      · show -1 * p.1 + 0 * p.2.1 = -1 * p.1
        ring
      · show 0 * p.1 + -1 * p.2.1 = -1 * p.2.1
        ring
      · show p.2.2 = (-1 : k) ^ (g + 1) * p.2.2
        rw [E2 g hg, one_mul]
    · intro h
      obtain ⟨t, -, h1, -, h3⟩ := h (1, 0, 1)
      have h1' : -1 * (1 : k) + 0 * 0 = t * 1 := h1
      have h3' : (1 : k) = t ^ (g + 1) * 1 := h3
      have ht1 : t = -1 := by linear_combination -h1'
      rw [ht1, mul_one] at h3'
      by_contra hodd
      rw [E1 g (Nat.not_odd_iff_even.mp hodd)] at h3'
      exact ne1 h3'
    · intro hg A p
      refine mkW g _ _ (-1) hm1 ?_ ?_ ?_
      · show (-1 * A.a + 0 * A.c) * p.1 + (-1 * A.b + 0 * A.d) * p.2.1 =
          -1 * (A.a * p.1 + A.b * p.2.1)
        ring
      · show (0 * A.a + -1 * A.c) * p.1 + (0 * A.b + -1 * A.d) * p.2.1 =
          -1 * (A.c * p.1 + A.d * p.2.1)
        ring
      · show p.2.2 = (-1 : k) ^ (g + 1) * p.2.2
        rw [E2 g hg, one_mul]
    · intro hg p
      refine mkW g _ _ (-1) hm1 ?_ ?_ ?_
      · show -1 * p.1 + 0 * p.2.1 = -1 * p.1
        ring
      · show 0 * p.1 + -1 * p.2.1 = -1 * p.2.1
        ring
      · show p.2.2 = (-1 : k) ^ (g + 1) * -p.2.2
        rw [E1 g hg]
        ring
    · intro hg p hnz hy0 hW
      obtain ⟨t, -, h1, h2', h3⟩ := hW
      exact NW g hg p.1 p.2.1 p.2.2 t hnz hy0 h1 h2' h3
  · intro h3
    have hi : (2 : k) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    have smul : ∀ A B : Mat2 k, IsSL2 A → IsSL2 B → IsSL2 (mat2Mul A B) := by
      intro A B hA hB
      have hA' : A.a * A.d - A.b * A.c = 1 := hA
      have hB' : B.a * B.d - B.b * B.c = 1 := hB
      show (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
        (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) = 1
      linear_combination (B.a * B.d - B.b * B.c) * hA' + hB'
    have sD : IsSL2 (⟨2, 0, 0, 2⁻¹⟩ : Mat2 k) := by
      show (2 : k) * 2⁻¹ - 0 * 0 = 1
      linear_combination hi
    have sD' : IsSL2 (⟨2⁻¹, 0, 0, 2⟩ : Mat2 k) := by
      show (2⁻¹ : k) * 2 - 0 * 0 = 1
      linear_combination hi
    have sU : ∀ x : k, IsSL2 (⟨1, x, 0, 1⟩ : Mat2 k) := by
      intro x
      show (1 : k) * 1 - x * 0 = 1
      ring
    have sL : ∀ x : k, IsSL2 (⟨1, 0, x, 1⟩ : Mat2 k) := by
      intro x
      show (1 : k) * 1 - 0 * x = 1
      ring
    have hDD' : mat2Mul (⟨2, 0, 0, 2⁻¹⟩ : Mat2 k) ⟨2⁻¹, 0, 0, 2⟩ = mat2One k := by
      simp only [mat2Mul, mat2One, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination hi
      · ring
      · ring
      · linear_combination hi
    have hD'D : mat2Mul (⟨2⁻¹, 0, 0, 2⟩ : Mat2 k) ⟨2, 0, 0, 2⁻¹⟩ = mat2One k := by
      simp only [mat2Mul, mat2One, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination hi
      · ring
      · ring
      · linear_combination hi
    have hUU : ∀ e : k, mat2Mul (⟨1, e, 0, 1⟩ : Mat2 k) ⟨1, -e, 0, 1⟩ = mat2One k := by
      intro e
      simp only [mat2Mul, mat2One, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    have hLL : ∀ e : k, mat2Mul (⟨1, 0, e, 1⟩ : Mat2 k) ⟨1, 0, -e, 1⟩ = mat2One k := by
      intro e
      simp only [mat2Mul, mat2One, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    have main1 : ∀ (χ : Mat2 k → k), IsSL2Char χ → ∀ A : Mat2 k, IsSL2 A → χ A = 1 := by
      intro χ hχ
      obtain ⟨hone, hmul⟩ := hχ
      have hU : ∀ b : k, χ ⟨1, b, 0, 1⟩ = 1 := by
        intro b
        have he : 3 * (b * 3⁻¹) = b := by
          rw [mul_comm b, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
        have hprod : mat2Mul (mat2Mul (mat2Mul (⟨2, 0, 0, 2⁻¹⟩ : Mat2 k) ⟨1, b * 3⁻¹, 0, 1⟩)
            ⟨2⁻¹, 0, 0, 2⟩) ⟨1, -(b * 3⁻¹), 0, 1⟩ = (⟨1, b, 0, 1⟩ : Mat2 k) := by
          simp only [mat2Mul, Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linear_combination hi
          · linear_combination (-(b * 3⁻¹)) * hi + he
          · ring
          · linear_combination hi
        calc χ ⟨1, b, 0, 1⟩
            = χ ⟨2, 0, 0, 2⁻¹⟩ * χ ⟨1, b * 3⁻¹, 0, 1⟩ * χ ⟨2⁻¹, 0, 0, 2⟩ *
                χ ⟨1, -(b * 3⁻¹), 0, 1⟩ := by
              rw [← hprod, hmul _ _ (smul _ _ (smul _ _ sD (sU _)) sD') (sU _),
                hmul _ _ (smul _ _ sD (sU _)) sD', hmul _ _ sD (sU _)]
          _ = (χ ⟨2, 0, 0, 2⁻¹⟩ * χ ⟨2⁻¹, 0, 0, 2⟩) *
                (χ ⟨1, b * 3⁻¹, 0, 1⟩ * χ ⟨1, -(b * 3⁻¹), 0, 1⟩) := by ring
          _ = 1 := by
              rw [← hmul _ _ sD sD', ← hmul _ _ (sU _) (sU _), hDD', hUU, hone, one_mul]
      have hL : ∀ c : k, χ ⟨1, 0, c, 1⟩ = 1 := by
        intro c
        have he : 3 * (c * 3⁻¹) = c := by
          rw [mul_comm c, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
        have hprod : mat2Mul (mat2Mul (mat2Mul (⟨2⁻¹, 0, 0, 2⟩ : Mat2 k) ⟨1, 0, c * 3⁻¹, 1⟩)
            ⟨2, 0, 0, 2⁻¹⟩) ⟨1, 0, -(c * 3⁻¹), 1⟩ = (⟨1, 0, c, 1⟩ : Mat2 k) := by
          simp only [mat2Mul, Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linear_combination hi
          · ring
          · linear_combination (-(c * 3⁻¹)) * hi + he
          · linear_combination hi
        calc χ ⟨1, 0, c, 1⟩
            = χ ⟨2⁻¹, 0, 0, 2⟩ * χ ⟨1, 0, c * 3⁻¹, 1⟩ * χ ⟨2, 0, 0, 2⁻¹⟩ *
                χ ⟨1, 0, -(c * 3⁻¹), 1⟩ := by
              rw [← hprod, hmul _ _ (smul _ _ (smul _ _ sD' (sL _)) sD) (sL _),
                hmul _ _ (smul _ _ sD' (sL _)) sD, hmul _ _ sD' (sL _)]
          _ = (χ ⟨2⁻¹, 0, 0, 2⟩ * χ ⟨2, 0, 0, 2⁻¹⟩) *
                (χ ⟨1, 0, c * 3⁻¹, 1⟩ * χ ⟨1, 0, -(c * 3⁻¹), 1⟩) := by ring
          _ = 1 := by
              rw [← hmul _ _ sD' sD, ← hmul _ _ (sL _) (sL _), hD'D, hLL, hone, one_mul]
      have case1 : ∀ A : Mat2 k, IsSL2 A → A.c ≠ 0 → χ A = 1 := by
        rintro ⟨a, b, c, d⟩ hA hc
        have hdet : a * d - b * c = 1 := hA
        have hc' : c ≠ 0 := hc
        have hx : (a - 1) * c⁻¹ * c = a - 1 := by
          rw [mul_assoc, inv_mul_cancel₀ hc', mul_one]
        have hy : (d - 1) * c⁻¹ * c = d - 1 := by
          rw [mul_assoc, inv_mul_cancel₀ hc', mul_one]
        have hP : mat2Mul (mat2Mul (⟨1, (a - 1) * c⁻¹, 0, 1⟩ : Mat2 k) ⟨1, 0, c, 1⟩)
            ⟨1, (d - 1) * c⁻¹, 0, 1⟩ = (⟨a, b, c, d⟩ : Mat2 k) := by
          simp only [mat2Mul, Mat2.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · linear_combination hx
          · refine mul_left_cancel₀ hc' ?_
            linear_combination ((d - 1) * c⁻¹ * c + 1) * hx + a * hy + hdet
          · ring
          · linear_combination hy
        rw [← hP, hmul _ _ (smul _ _ (sU _) (sL _)) (sU _), hmul _ _ (sU _) (sL _),
          hU ((a - 1) * c⁻¹), hL c, hU ((d - 1) * c⁻¹)]
        ring
      intro A hA
      by_cases hc : A.c = 0
      · have hA' : A.a * A.d - A.b * A.c = 1 := hA
        have hd : A.d ≠ 0 := by
          intro hd
          rw [hc, hd, mul_zero, mul_zero, sub_zero] at hA'
          exact zero_ne_one hA'
        have hBc : (mat2Mul A ⟨1, 0, 1, 1⟩).c ≠ 0 := by
          show A.c * 1 + A.d * 1 ≠ 0
          rw [hc, zero_mul, zero_add, mul_one]
          exact hd
        have e1 := hmul A ⟨1, 0, 1, 1⟩ hA (sL 1)
        rw [hL 1, mul_one] at e1
        rw [← e1]
        exact case1 _ (smul _ _ hA (sL 1)) hBc
      · exact case1 A hA hc
    refine ⟨main1, ?_⟩
    intro g hg χ hχ p hnz hy0
    have sN : IsSL2 (mat2NegOne k) := by
      show (-1 : k) * -1 - 0 * 0 = 1
      ring
    have hχ1 : χ (mat2NegOne k) = 1 := main1 χ hχ _ sN
    refine ⟨?_, ?_⟩
    · refine mkW g _ _ (-1) hm1 ?_ ?_ ?_
      · show -1 * p.1 + 0 * p.2.1 = -1 * p.1
        ring
      · show 0 * p.1 + -1 * p.2.1 = -1 * p.2.1
        ring
      · show χ (mat2NegOne k) * p.2.2 = (-1 : k) ^ (g + 1) * -p.2.2
        rw [hχ1, E1 g hg]
        ring
    · intro hW
      obtain ⟨t, -, h1, h2', h3'⟩ := hW
      have h3'' : χ (mat2NegOne k) * p.2.2 = t ^ (g + 1) * p.2.2 := h3'
      rw [hχ1, one_mul] at h3''
      exact NW g hg p.1 p.2.1 p.2.2 t hnz hy0 h1 h2' h3''
