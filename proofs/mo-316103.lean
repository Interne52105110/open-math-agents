import OMAStatements.S_mo_316103
import Mathlib

/-!
Parts 1 and 2: under `TwoWay` both projections of the root set onto a box are bijections,
an interval of radius `X` has `2 X - 1` integers, and every coordinate projection of the
root set is onto its interval, so a nonzero polynomial vanishing there has at least
`2 X - 1` roots. Part 3: take `a = x + 2^(m+1) y + 2^(3+m(k+7)) x y` and `b = -a`. On the
box of radius `2^m` the map `a` is injective (the mixed coefficient dominates the linear
part), so the roots are exactly the diagonal; the quadratic part `M (x₀x₁ - x₂x₃)` is not a
product of two linear forms; and `m` is chosen with `(C + 1) (m + 1)^d < 2^(m+1)`.
-/

open OMA.S_mo_316103 in
theorem OMA.solution : type_of% @OMA.S_mo_316103.main := by
  have hcardI : ∀ X : ℕ, Nat.card (Interval X) = 2 * X - 1 := by
    intro X
    have e : Interval X ≃ ↥(Finset.Ioo (-(X : ℤ)) (X : ℤ)) :=
      Equiv.subtypeEquivRight (fun x => by rw [Finset.mem_Ioo, abs_lt])
    rw [Nat.card_congr e, Nat.card_eq_finsetCard, Int.card_Ioo]
    omega
  have hB : ∀ X Y : ℕ, Nat.card (Box X Y) = (2 * X - 1) * (2 * Y - 1) := by
    intro X Y
    show Nat.card (Interval X × Interval Y) = _
    rw [Nat.card_prod, hcardI, hcardI]
  have p1 : ∀ (a b : Block) (X Y U V : ℕ), TwoWay a b X Y U V →
      Nat.card (Roots a b X Y U V) = (2 * X - 1) * (2 * Y - 1) ∧
      Nat.card (Roots a b X Y U V) = (2 * U - 1) * (2 * V - 1) ∧
      Nat.card (Box X Y × Box U V) = Nat.card (Roots a b X Y U V) ^ 2 := by
    intro a b X Y U V hT
    obtain ⟨h1, h2⟩ := hT
    have e1 : Nat.card (Roots a b X Y U V) = Nat.card (Box X Y) := by
      refine Nat.card_eq_of_bijective (fun r => r.val.1) ⟨?_, ?_⟩
      · intro r r' h
        have h' : r.val.1 = r'.val.1 := h
        apply Subtype.ext
        apply Prod.ext h'
        exact (h1 r.val.1).unique r.property (by rw [h']; exact r'.property)
      · intro p
        obtain ⟨q, hq, -⟩ := h1 p
        exact ⟨⟨(p, q), hq⟩, rfl⟩
    have e2 : Nat.card (Roots a b X Y U V) = Nat.card (Box U V) := by
      refine Nat.card_eq_of_bijective (fun r => r.val.2) ⟨?_, ?_⟩
      · intro r r' h
        have h' : r.val.2 = r'.val.2 := h
        apply Subtype.ext
        refine Prod.ext ?_ h'
        exact (h2 r.val.2).unique r.property (by rw [h']; exact r'.property)
      · intro q
        obtain ⟨p, hp, -⟩ := h2 q
        exact ⟨⟨(p, q), hp⟩, rfl⟩
    refine ⟨e1.trans (hB X Y), e2.trans (hB U V), ?_⟩
    rw [Nat.card_prod, ← e1, ← e2, sq]
  have hEl : ∀ (X : ℕ) (R : Type) (coord : R → Interval X),
      Function.Surjective coord → EliminantBound coord := by
    intro X R coord hs P hP hz
    have hsub : ((Finset.Ioo (-(X : ℤ)) (X : ℤ)).image (fun z : ℤ => (z : ℚ))).val
        ⊆ P.roots := by
      intro t ht
      rw [Finset.mem_val, Finset.mem_image] at ht
      obtain ⟨z, hz1, rfl⟩ := ht
      rw [Finset.mem_Ioo] at hz1
      obtain ⟨r, hr⟩ := hs ⟨z, abs_lt.mpr hz1⟩
      have h3 := hz r
      rw [hr] at h3
      exact (Polynomial.mem_roots hP).mpr h3
    have hc := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Ioo] at hc
    omega
  have hnq : ∀ M N : ℚ, M ≠ 0 → N ≠ 0 → ¬ ∃ u v : Fin 4 → ℚ, ∀ x : Fin 4 → ℚ,
      M * x 0 * x 1 + N * x 2 * x 3 = (∑ i, u i * x i) * (∑ i, v i * x i) := by
    intro M N hM hN
    rintro ⟨u, v, h⟩
    have key : ∀ a b c d : ℚ, M * a * b + N * c * d
        = (u 0 * a + u 1 * b + u 2 * c + u 3 * d)
          * (v 0 * a + v 1 * b + v 2 * c + v 3 * d) := by
      intro a b c d
      have h1 := h ![a, b, c, d]
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
      exact h1
    have p00 : u 0 * v 0 = 0 := by linear_combination -(key 1 0 0 0)
    have p11 : u 1 * v 1 = 0 := by linear_combination -(key 0 1 0 0)
    have p22 : u 2 * v 2 = 0 := by linear_combination -(key 0 0 1 0)
    have p33 : u 3 * v 3 = 0 := by linear_combination -(key 0 0 0 1)
    have p01 : u 0 * v 1 + u 1 * v 0 = M := by
      linear_combination -(key 1 1 0 0) - p00 - p11
    have p23 : u 2 * v 3 + u 3 * v 2 = N := by
      linear_combination -(key 0 0 1 1) - p22 - p33
    have p02 : u 0 * v 2 + u 2 * v 0 = 0 := by
      linear_combination -(key 1 0 1 0) - p00 - p22
    have p03 : u 0 * v 3 + u 3 * v 0 = 0 := by
      linear_combination -(key 1 0 0 1) - p00 - p33
    rcases mul_eq_zero.mp p00 with h0 | h0
    · rw [h0] at p01 p02 p03
      have hv0 : v 0 ≠ 0 := by
        intro hv
        rw [hv] at p01
        exact hM (by linear_combination -p01)
      have e2 : u 2 * v 0 = 0 := by linear_combination p02
      have e3 : u 3 * v 0 = 0 := by linear_combination p03
      have hu2 : u 2 = 0 := (mul_eq_zero.mp e2).resolve_right hv0
      have hu3 : u 3 = 0 := (mul_eq_zero.mp e3).resolve_right hv0
      rw [hu2, hu3] at p23
      exact hN (by linear_combination -p23)
    · rw [h0] at p01 p02 p03
      have hu0 : u 0 ≠ 0 := by
        intro hu
        rw [hu] at p01
        exact hM (by linear_combination -p01)
      have e2 : u 0 * v 2 = 0 := by linear_combination p02
      have e3 : u 0 * v 3 = 0 := by linear_combination p03
      have hv2 : v 2 = 0 := (mul_eq_zero.mp e2).resolve_left hu0
      have hv3 : v 3 = 0 := (mul_eq_zero.mp e3).resolve_left hu0
      rw [hv2, hv3] at p23
      exact hN (by linear_combination -p23)
  have hinj : ∀ (T M x y x' y' : ℤ), 1 ≤ T → 8 * T ^ 2 ≤ M →
      |x| < T → |y| < T → |x'| < T → |y'| < T →
      x + M * x * y + 2 * T * y = x' + M * x' * y' + 2 * T * y' → x = x' ∧ y = y' := by
    intro T M x y x' y' hT hM hx hy hx' hy' h
    rw [abs_lt] at hx hy hx' hy'
    have hTT : T ≤ T ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hT)]
    have hM0 : 0 ≤ M := by linarith [sq_nonneg T]
    have hMD : M * (x * y - x' * y') = (x' - x) + 2 * T * (y' - y) := by
      linear_combination h
    have hD : x * y - x' * y' = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : x * y - x' * y' ≤ -1 := by linarith [Int.add_one_le_iff.mpr hlt]
        have hp2 : M * (x * y - x' * y') ≤ M * (-1) :=
          mul_le_mul_of_nonneg_left h1 hM0
        have hp1 : 2 * T * (-(2 * T)) ≤ 2 * T * (y' - y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      · have h1 : 1 ≤ x * y - x' * y' := by linarith [Int.add_one_le_iff.mpr hgt]
        have hp2 : M * 1 ≤ M * (x * y - x' * y') :=
          mul_le_mul_of_nonneg_left h1 hM0
        have hp1 : 2 * T * (y' - y) ≤ 2 * T * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
    have hxy : (x' - x) + 2 * T * (y' - y) = 0 := by
      linear_combination M * hD - h
    have hy_eq : y' - y = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : y' - y ≤ -1 := by linarith [Int.add_one_le_iff.mpr hlt]
        have hp : 2 * T * (y' - y) ≤ 2 * T * (-1) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
      · have h1 : 1 ≤ y' - y := by linarith [Int.add_one_le_iff.mpr hgt]
        have hp : 2 * T * 1 ≤ 2 * T * (y' - y) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
    rw [hy_eq, mul_zero, add_zero] at hxy
    exact ⟨by linarith, by linarith⟩
  have growth : ∀ C d : ℕ, ∃ N : ℕ, 2 ≤ N ∧ (C + 1) * N ^ d < 2 ^ N := by
    intro C d
    have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
    have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    have ev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((C : ℝ) + 1) by positivity))
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ev
    refine ⟨max N0 2, le_max_right _ _, ?_⟩
    have h1 : ((max N0 2 : ℕ) : ℝ) ^ d / 2 ^ (max N0 2) < 1 / ((C : ℝ) + 1) :=
      hN0 _ (le_max_left _ _)
    generalize max N0 2 = N at h1 ⊢
    have hpos : (0 : ℝ) < 2 ^ N := by positivity
    have h3 : (N : ℝ) ^ d < 1 / ((C : ℝ) + 1) * 2 ^ N := by
      have h2 := mul_lt_mul_of_pos_right h1 hpos
      rwa [div_mul_cancel₀ _ hpos.ne'] at h2
    have e : ((C : ℝ) + 1) * (1 / ((C : ℝ) + 1) * 2 ^ N) = 2 ^ N := by
      rw [one_div, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    have h4 : ((C : ℝ) + 1) * (N : ℝ) ^ d < 2 ^ N := by
      linarith [mul_lt_mul_of_pos_left h3 hC]
    exact_mod_cast h4
  refine ⟨p1, ?_, ?_⟩
  · intro a b X Y U V hX hY hU hV hT
    obtain ⟨h1, h2⟩ := hT
    have x0 : Interval X := ⟨0, by simpa using hX⟩
    have y0 : Interval Y := ⟨0, by simpa using hY⟩
    have u0 : Interval U := ⟨0, by simpa using hU⟩
    have v0 : Interval V := ⟨0, by simpa using hV⟩
    refine ⟨hEl X _ _ ?_, hEl Y _ _ ?_, hEl U _ _ ?_, hEl V _ _ ?_⟩
    · intro x
      obtain ⟨q, hq, -⟩ := h1 (x, y0)
      exact ⟨⟨((x, y0), q), hq⟩, rfl⟩
    · intro y
      obtain ⟨q, hq, -⟩ := h1 (x0, y)
      exact ⟨⟨((x0, y), q), hq⟩, rfl⟩
    · intro u
      obtain ⟨p, hp, -⟩ := h2 (u, v0)
      exact ⟨⟨(p, (u, v0)), hp⟩, rfl⟩
    · intro v
      obtain ⟨p, hp, -⟩ := h2 (u0, v)
      exact ⟨⟨(p, (u0, v)), hp⟩, rfl⟩
  · intro k C d
    obtain ⟨N, hN2, hN⟩ := growth C d
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hna : ∀ e : ℕ, ((2 : ℤ) ^ e).natAbs = 2 ^ e := by
      intro e
      rw [Int.natAbs_pow]
      rfl
    have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by norm_num
    have hT1 : (1 : ℤ) ≤ 2 ^ m := by exact_mod_cast Nat.one_le_two_pow
    have hM8 : (8 : ℤ) * ((2 : ℤ) ^ m) ^ 2 ≤ 2 ^ (3 + m * (k + 7)) := by
      have hn : 2 ^ (3 + 2 * m) ≤ 2 ^ (3 + m * (k + 7)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
      have e8 : (8 : ℤ) * ((2 : ℤ) ^ m) ^ 2 = 2 ^ (3 + 2 * m) := by
        rw [pow_add, pow_mul']
        norm_num
      rw [e8]
      exact_mod_cast hn
    have h2 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have htw : TwoWay (⟨1, 2 ^ (3 + m * (k + 7)), 2 ^ (m + 1)⟩ : Block)
        ⟨-1, -2 ^ (3 + m * (k + 7)), -2 ^ (m + 1)⟩ (2 ^ m) (2 ^ m) (2 ^ m) (2 ^ m) := by
      have hroot : ∀ p q : Box (2 ^ m) (2 ^ m),
          IsRoot (⟨1, 2 ^ (3 + m * (k + 7)), 2 ^ (m + 1)⟩ : Block)
            ⟨-1, -2 ^ (3 + m * (k + 7)), -2 ^ (m + 1)⟩ p q ↔ p = q := by
        intro p q
        constructor
        · intro h
          have h' : (1 : ℤ) * p.1.val + (2 : ℤ) ^ (3 + m * (k + 7)) * p.1.val * p.2.val
              + (2 : ℤ) ^ (m + 1) * p.2.val
              + (-1 * q.1.val + -(2 : ℤ) ^ (3 + m * (k + 7)) * q.1.val * q.2.val
                + -(2 : ℤ) ^ (m + 1) * q.2.val) = 0 := h
          have hb := hinj (2 ^ m) (2 ^ (3 + m * (k + 7))) p.1.val p.2.val q.1.val q.2.val
            hT1 hM8
            (by rw [← hcast]; exact p.1.property) (by rw [← hcast]; exact p.2.property)
            (by rw [← hcast]; exact q.1.property) (by rw [← hcast]; exact q.2.property)
            (by rw [h2] at h'; linear_combination h')
          exact Prod.ext (Subtype.ext hb.1) (Subtype.ext hb.2)
        · rintro rfl
          show (1 : ℤ) * p.1.val + (2 : ℤ) ^ (3 + m * (k + 7)) * p.1.val * p.2.val
              + (2 : ℤ) ^ (m + 1) * p.2.val
              + (-1 * p.1.val + -(2 : ℤ) ^ (3 + m * (k + 7)) * p.1.val * p.2.val
                + -(2 : ℤ) ^ (m + 1) * p.2.val) = 0
          ring
      exact ⟨fun p => ⟨p, (hroot p p).mpr rfl, fun q hq => ((hroot p q).mp hq).symm⟩,
        fun q => ⟨q, (hroot q q).mpr rfl, fun p hp => (hroot p q).mp hp⟩⟩
    have hc := (p1 _ _ _ _ _ _ htw).1
    refine ⟨m, hm1, ⟨1, 2 ^ (3 + m * (k + 7)), 2 ^ (m + 1)⟩,
      ⟨-1, -2 ^ (3 + m * (k + 7)), -2 ^ (m + 1)⟩, ?_⟩
    intro X W
    have hWv : W = 2 ^ (3 + m * (k + 9)) := by
      have t1 : 2 ^ (3 + m * (k + 7)) * 2 ^ m * 2 ^ m = 2 ^ (3 + m * (k + 9)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      have t2 : 1 * 2 ^ m ≤ 2 ^ (3 + m * (k + 9)) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
      have t3 : 2 ^ (m + 1) * 2 ^ m ≤ 2 ^ (3 + m * (k + 9)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
      show max (max ((1 : ℤ).natAbs * 2 ^ m)
            (max (((2 : ℤ) ^ (3 + m * (k + 7))).natAbs * 2 ^ m * 2 ^ m)
              (((2 : ℤ) ^ (m + 1)).natAbs * 2 ^ m)))
          (max ((-1 : ℤ).natAbs * 2 ^ m)
            (max ((-(2 : ℤ) ^ (3 + m * (k + 7))).natAbs * 2 ^ m * 2 ^ m)
              ((-(2 : ℤ) ^ (m + 1)).natAbs * 2 ^ m))) = 2 ^ (3 + m * (k + 9))
      simp only [Int.natAbs_neg, hna, Int.natAbs_one]
      rw [max_self, t1, max_eq_left t3, max_eq_right t2]
    refine ⟨?_, ?_, rfl, ?_, htw, hWv, ?_, ?_, ?_, ?_, ?_⟩
    · show (1 : ℤ) ≠ 0 ∧ (2 : ℤ) ^ (3 + m * (k + 7)) ≠ 0 ∧ (2 : ℤ) ^ (m + 1) ≠ 0
      exact ⟨one_ne_zero, pow_ne_zero _ two_ne_zero, pow_ne_zero _ two_ne_zero⟩
    · show (-1 : ℤ) ≠ 0 ∧ -(2 : ℤ) ^ (3 + m * (k + 7)) ≠ 0 ∧ -(2 : ℤ) ^ (m + 1) ≠ 0
      exact ⟨neg_ne_zero.mpr one_ne_zero, neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero),
        neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)⟩
    · exact hnq (((2 : ℤ) ^ (3 + m * (k + 7)) : ℤ) : ℚ)
        ((-(2 : ℤ) ^ (3 + m * (k + 7)) : ℤ) : ℚ)
        (Int.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
        (Int.cast_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))
    · rw [hWv]
      show (2 ^ m) ^ k < 2 ^ (3 + m * (k + 9))
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
    · rw [hWv]
      show (2 ^ m) ^ 8 < 2 ^ (3 + m * (k + 9))
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
    · rw [hWv]
      show max ((2 ^ m) ^ 4) ((2 ^ m) ^ 4) < 2 ^ (3 + m * (k + 9))
      rw [max_self, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
    · rw [hWv]
      show max ((2 ^ m) ^ 4) ((2 ^ m) ^ 2) ^ 3 < (2 ^ (3 + m * (k + 9))) ^ 2
      have h42 : (2 ^ m) ^ 2 ≤ (2 ^ m) ^ 4 :=
        Nat.pow_le_pow_right (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) (by norm_num)
      rw [max_eq_left h42, ← pow_mul, ← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith [Nat.zero_le (m * k)])
    · have h5 : C * (m + 1) ^ d < 2 * 2 ^ m := by
        rw [← pow_succ']
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ C)) hN
      have h6 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
      have h7 : 2 * 2 ^ m ≤ (2 * 2 ^ m - 1) * (2 * 2 ^ m - 1) := by
        obtain ⟨s, hs⟩ : ∃ s, 2 ^ m = s + 2 := ⟨2 ^ m - 2, by omega⟩
        rw [hs]
        have e : 2 * (s + 2) - 1 = 2 * s + 3 := by omega
        rw [e]
        nlinarith
      exact lt_of_lt_of_le h5 (le_of_le_of_eq h7 hc.symm)
