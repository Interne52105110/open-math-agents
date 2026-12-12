import OMAStatements.S_mo_389208
import Mathlib

/-!
Part 1: each `b + j` is a root of `X^p - X - (b^p - b)` (Frobenius and `j^p = j`); the roots are
distinct, so the monic product of degree `p` divides this monic polynomial of degree `p`.
Part 2: `v(-1) = v(1) = 0`, `v r = ∑ v(y_j)`, and two indices of positive valuation would give
`v(y_i - y_j) ≥ 1`.
Part 3: `P(a) = 0`, `deg P ≤ ∑ m_i`, `P ≠ 0` (leading coefficient or `P = f q(a)`), and the
derivative criterion for multiplicity `> 1`.
Part 4: `p = 2`, `f = (X - 1)^2`, `q = X^3`, `a = 1`, so `P = (X - 1)^2`; then Part 2 forces the
special valuation to be `2`.
Part 5: parity of `(p - 1)(∑ (m_i + 1) - 2)` and `v(t^n) = n` by induction.
-/

open OMA.S_mo_389208 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_389208.main := by
  have part2 : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (v : R → ℕ)
      (_hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
      (_hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
      (y : ZMod p → R) (r : R)
      (_hprod : (∏ j : ZMod p, y j) = r)
      (_hnz : ∀ j : ZMod p, y j ≠ 0) (_hrnz : r ≠ 0)
      (_hr : 1 ≤ v r)
      (_hsep : ∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0),
      ∃ j₀ : ZMod p,
        1 ≤ v (y j₀) ∧
        (∀ j : ZMod p, j ≠ j₀ → v (y j) = 0) ∧
        v (y j₀) = v r := by
    intro p _ R _ v hmul hultra y r hprod hnz hrnz hr hsep
    have : Nontrivial R := ⟨⟨y 0, 0, hnz 0⟩⟩
    have v1 : v 1 = 0 := by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at h
      omega
    have vm1 : v (-1) = 0 := by
      have h := hmul (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
      rw [neg_mul_neg, mul_one, v1] at h
      omega
    have vneg : ∀ u : R, u ≠ 0 → v (-u) = v u := by
      intro u hu
      have h := hmul (-1) u (neg_ne_zero.mpr one_ne_zero) hu
      rw [neg_one_mul, vm1, zero_add] at h
      exact h
    have hpart : ∀ s : Finset (ZMod p), ∏ j ∈ s, y j ≠ 0 := by
      intro s h
      apply hrnz
      rw [← hprod, ← Finset.prod_mul_prod_compl s y, h, zero_mul]
    have hsum : ∀ s : Finset (ZMod p), v (∏ j ∈ s, y j) = ∑ j ∈ s, v (y j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using v1
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, hmul _ _ (hnz j) (hpart s), ih]
    have htot : v r = ∑ j, v (y j) := by
      rw [← hprod]
      exact hsum Finset.univ
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun j => v (y j)) (by omega)
    have hoth : ∀ j : ZMod p, j ≠ j₀ → v (y j) = 0 := by
      intro j hj
      by_contra hne
      have h := hultra (y j₀) (-(y j))
      rw [← sub_eq_add_neg, hsep j₀ j (Ne.symm hj), vneg _ (hnz j)] at h
      omega
    refine ⟨j₀, by omega, hoth, ?_⟩
    rw [htot, Finset.sum_eq_single j₀ (fun j _ hj => hoth j hj) (by simp)]
  refine ⟨?_, part2, ?_, ?_, ?_⟩
  · intro p hp k _ _ b
    have hNZ : NeZero p := ⟨hp.out.ne_zero⟩
    have hc : ∀ j : ZMod p, zmodCast k j = ZMod.castHom (dvd_refl p) k j := by
      intro j
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rfl
    have hinj : Function.Injective (ZMod.castHom (dvd_refl p) k) :=
      (ZMod.castHom (dvd_refl p) k).injective
    refine ⟨?_, ?_⟩
    · simp only [hc]
      have hinj' : Function.Injective (fun j : ZMod p => b + ZMod.castHom (dvd_refl p) k j) :=
        fun a c h => hinj (add_left_cancel h)
      have hp1 : 1 < p := hp.out.one_lt
      apply eq_of_monic_of_dvd_of_natDegree_le
      · exact monic_prod_X_sub_C _ _
      · have e : (X ^ p - X - C (b ^ p - b) : k[X]) = X ^ p - (X + C (b ^ p - b)) := by ring
        rw [e]
        apply monic_X_pow_sub
        rw [degree_X_add_C]
        exact_mod_cast hp1
      · apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj').set_pairwise _)
        intro j _
        rw [dvd_iff_isRoot]
        show eval (b + ZMod.castHom (dvd_refl p) k j) (X ^ p - X - C (b ^ p - b)) = 0
        rw [eval_sub, eval_sub, eval_pow, eval_X, eval_C, add_pow_char, ← map_pow,
          ZMod.pow_card]
        ring
      · rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, mul_one]
        have h1 := natDegree_sub_le (X ^ p - X : k[X]) (C (b ^ p - b))
        have h2 := natDegree_sub_le (X ^ p : k[X]) X
        rw [natDegree_C] at h1
        rw [natDegree_X_pow, natDegree_X] at h2
        omega
    · intro j₁ j₂ hj
      rw [hc, hc, add_sub_add_left_eq_sub, sub_ne_zero]
      exact fun h => hj (hinj h)
  · intro k _ r poles mults f a hm_pos hpoles hf_nz hf_deg q P
    have hqdef : q = ∏ i : Fin r, (X - C (poles i)) ^ (mults i) := rfl
    have hPdef : P = f * C (q.eval a) - C (f.eval a) * q := rfl
    have hqmonic : q.Monic := by
      rw [hqdef]
      exact monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)
    have hqdeg : q.natDegree = ∑ i : Fin r, mults i := by
      rw [hqdef, natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
      simp [natDegree_pow]
    have hqa : q.eval a ≠ 0 := by
      rw [hqdef, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by
        rw [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr (hpoles i))
    have hroot : P.IsRoot a := by
      show P.eval a = 0
      rw [hPdef, eval_sub, eval_mul, eval_mul, eval_C, eval_C]
      ring
    have hdegP : P.natDegree ≤ ∑ i : Fin r, mults i := by
      have h1 := natDegree_sub_le (f * C (q.eval a)) (C (f.eval a) * q)
      have h2 := natDegree_mul_le (p := f) (q := C (q.eval a))
      have h3 := natDegree_mul_le (p := C (f.eval a)) (q := q)
      rw [natDegree_C] at h2 h3
      rw [hPdef]
      omega
    have hP0 : P ≠ 0 := by
      by_cases hfa : f.eval a = 0
      · rw [hPdef, hfa, C_0, zero_mul, sub_zero]
        exact mul_ne_zero hf_nz (C_ne_zero.mpr hqa)
      · have hqc : q.coeff (∑ i : Fin r, mults i) = 1 := hqdeg ▸ hqmonic.coeff_natDegree
        have hcf : P.coeff (∑ i : Fin r, mults i) = -f.eval a := by
          rw [hPdef, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hf_deg,
            hqc]
          ring
        intro h
        rw [h, coeff_zero] at hcf
        exact hfa (by linear_combination hcf)
    have hpos : 1 ≤ rootMultiplicity a P := (rootMultiplicity_pos hP0).mpr hroot
    have hder : (derivative P).eval a =
        f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a := by
      rw [hPdef]
      simp [derivative_mul]
    refine ⟨hP0, hpos, ?_, ?_⟩
    · have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd P a) hP0
      rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h
      omega
    · constructor
      · intro h1 h0
        have h := (one_lt_rootMultiplicity_iff_isRoot hP0).mpr
          ⟨hroot, (show (derivative P).eval a = 0 by rw [hder]; exact h0)⟩
        omega
      · intro hne
        have hle : ¬ 1 < rootMultiplicity a P := fun hlt =>
          hne (by rw [← hder]; exact ((one_lt_rootMultiplicity_iff_isRoot hP0).mp hlt).2)
        omega
  · refine ⟨2, ⟨Nat.prime_two⟩, ((X - C 1) ^ 2 : Polynomial (ZMod 2)), fun _ => 0, fun _ => 3, 1,
      fun _ => by norm_num, fun _ => one_ne_zero, pow_ne_zero _ (X_sub_C_ne_zero 1), ?_, ?_⟩
    · rw [natDegree_pow, natDegree_X_sub_C]
      simp
    · intro q P
      have hP : P = (X - C 1) ^ 2 := by simp [P, q, asDiffNum, asDenom]
      have h2 : rootMultiplicity 1 P = 2 := by
        rw [hP]
        exact rootMultiplicity_X_sub_C_pow 1 2
      refine ⟨h2.ge, ?_⟩
      intro R _ v hmul hultra y r hprod hnz hrnz hvr hsep j
      rw [h2] at hvr
      obtain ⟨j₀, -, hoth, heq⟩ :=
        part2 2 R v hmul hultra y r hprod hnz hrnz (by omega) hsep
      by_cases hj : j = j₀
      · subst hj
        omega
      · rw [hoth j hj]
        omega
  · intro p hp r _ mults _ hndvd
    refine ⟨?_, ?_⟩
    · unfold garciaTwiceGenus
      rcases hp.out.eq_two_or_odd' with h2 | hodd
      · subst h2
        apply dvd_mul_of_dvd_right
        have hs : 2 ∣ ∑ i : Fin r, (mults i + 1) :=
          Finset.dvd_sum fun i _ => by have := hndvd i; omega
        omega
      · apply dvd_mul_of_dvd_left
        obtain ⟨m, hm⟩ := hodd
        omega
    · intro R _ _ v hmul t ht hvt n _
      refine ⟨pow_ne_zero n ht, ?_⟩
      have v1 : v 1 = 0 := by
        have h := hmul 1 1 one_ne_zero one_ne_zero
        rw [mul_one] at h
        omega
      have hpow : ∀ m : ℕ, v (t ^ m) = m := by
        intro m
        induction m with
        | zero => simpa using v1
        | succ m ih => rw [pow_succ, hmul _ _ (pow_ne_zero m ht) ht, ih, hvt]
      exact hpow n
