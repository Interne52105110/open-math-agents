import OMAStatements.S_mo_254615
import Mathlib

/-!
Natural case: the filtered set is exactly `n.divisorsAntidiagonal`, whose cardinality is that
of `n.divisors` (`Nat.map_div_right_divisors`). Integer case: split by the sign of the first
coordinate; each half is in bijection with `n.divisorsAntidiagonal`, via
`(a, b) ↦ (a.toNat, b.toNat)` and `(a, b) ↦ ((-a).toNat, (-b).toNat)` respectively.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hA : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hdiv : ∀ x y : ℕ, x * y = n → (0 < x ∧ x ≤ n) ∧ (0 < y ∧ y ≤ n) := by
    intro x y h
    have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; omega)
    exact ⟨⟨hx, Nat.le_of_dvd hn ⟨y, h.symm⟩⟩, hy,
      Nat.le_of_dvd hn ⟨x, by rw [← h, mul_comm]⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hA]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, hn.ne'⟩
    · rintro ⟨h, _⟩
      have hd := hdiv x y h
      exact ⟨⟨⟨hd.1.1, hd.1.2⟩, hd.2.1, hd.2.2⟩, h⟩
  · set T := (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      fun p => p.1 * p.2 = (n : ℤ) with hT
    have hP : (T.filter fun p => 0 < p.1).card = n.divisorsAntidiagonal.card := by
      apply Finset.card_nbij' (fun p : ℤ × ℤ => (p.1.toNat, p.2.toNat))
        (fun q : ℕ × ℕ => ((q.1 : ℤ), (q.2 : ℤ)))
      · rintro ⟨a, b⟩ hp
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisorsAntidiagonal] at hp ⊢
        obtain ⟨⟨_, hab⟩, ha⟩ := hp
        have hb : 0 < b := by nlinarith
        refine ⟨?_, hn.ne'⟩
        have h1 : ((a.toNat * b.toNat : ℕ) : ℤ) = n := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]
          exact hab
        exact_mod_cast h1
      · rintro ⟨x, y⟩ hq
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisorsAntidiagonal] at hq ⊢
        have hd := hdiv x y hq.1
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by exact_mod_cast hq.1⟩, by omega⟩
      · rintro ⟨a, b⟩ hp
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          at hp
        obtain ⟨⟨_, hab⟩, ha⟩ := hp
        have hb : 0 < b := by nlinarith
        show ((a.toNat : ℤ), (b.toNat : ℤ)) = (a, b)
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]
      · rintro ⟨x, y⟩ _
        show (((x : ℤ)).toNat, ((y : ℤ)).toNat) = (x, y)
        rw [Int.toNat_natCast, Int.toNat_natCast]
    have hN : (T.filter fun p => ¬ 0 < p.1).card = n.divisorsAntidiagonal.card := by
      apply Finset.card_nbij' (fun p : ℤ × ℤ => ((-p.1).toNat, (-p.2).toNat))
        (fun q : ℕ × ℕ => (-(q.1 : ℤ), -(q.2 : ℤ)))
      · rintro ⟨a, b⟩ hp
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisorsAntidiagonal] at hp ⊢
        obtain ⟨⟨_, hab⟩, ha⟩ := hp
        have ha' : a < 0 := by
          rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
          · exact h
          · rw [h, zero_mul] at hab
            omega
        have hb : b < 0 := by nlinarith
        refine ⟨?_, hn.ne'⟩
        have h1 : (((-a).toNat * (-b).toNat : ℕ) : ℤ) = n := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -a),
            Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -b), neg_mul_neg]
          exact hab
        exact_mod_cast h1
      · rintro ⟨x, y⟩ hq
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisorsAntidiagonal] at hq ⊢
        have hd := hdiv x y hq.1
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩, by omega⟩
        rw [neg_mul_neg]
        exact_mod_cast hq.1
      · rintro ⟨a, b⟩ hp
        simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          at hp
        obtain ⟨⟨_, hab⟩, ha⟩ := hp
        have ha' : a < 0 := by
          rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
          · exact h
          · rw [h, zero_mul] at hab
            omega
        have hb : b < 0 := by nlinarith
        show (-((-a).toNat : ℤ), -((-b).toNat : ℤ)) = (a, b)
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -a),
          Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -b), neg_neg, neg_neg]
      · rintro ⟨x, y⟩ _
        show ((-(-(x : ℤ))).toNat, (-(-(y : ℤ))).toNat) = (x, y)
        rw [neg_neg, neg_neg, Int.toNat_natCast, Int.toNat_natCast]
    have htot := Finset.card_filter_add_card_filter_not (s := T) (fun p : ℤ × ℤ => 0 < p.1)
    omega
