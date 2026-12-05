import OMAStatements.S_mo_473109
import Mathlib

/-! With `e j = x j ^ (p - 1)` (equal to `0` or `1` on the prime field), the function
`∑ i, e i * ∏ j < i, (1 - e j)` equals `1` at every nonzero point (only the first nonzero coordinate
contributes). Expanding the products gives monomials `± e i * ∏ j ∈ S, e j`; raising the exponent of
`x i` from `p - 1` to `(p - 1) * |Sᶜ|` does not change the values and makes every monomial of
degree `(p - 1) * (n + 1)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  intro p n hp
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  have main : ∃ P : MvPolynomial (Fin (n + 1)) (ZMod p), P.IsHomogeneous ((p - 1) * (n + 1)) ∧
      ∀ x : Fin (n + 1) → ZMod p, x ≠ 0 → MvPolynomial.eval x P = 1 := by
    refine ⟨∑ i : Fin (n + 1), ∑ S ∈ (Finset.univ.filter (· < i)).powerset,
      (∏ j ∈ S, -(MvPolynomial.X j) ^ (p - 1)) * MvPolynomial.X i ^ ((p - 1) * Sᶜ.card), ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ (fun S _ => ?_))
      have h1 : (∏ j ∈ S, -(MvPolynomial.X j : MvPolynomial (Fin (n + 1)) (ZMod p)) ^ (p - 1)).IsHomogeneous
          (∑ _j ∈ S, (p - 1)) :=
        MvPolynomial.IsHomogeneous.prod _ _ _
          (fun j _ => (MvPolynomial.isHomogeneous_X_pow j (p - 1)).neg)
      have h2 := h1.mul (MvPolynomial.isHomogeneous_X_pow i ((p - 1) * Sᶜ.card) :
        (MvPolynomial.X i ^ ((p - 1) * Sᶜ.card) :
          MvPolynomial (Fin (n + 1)) (ZMod p)).IsHomogeneous _)
      have hc : S.card + Sᶜ.card = n + 1 := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hd : (p - 1) * (n + 1) = ∑ _j ∈ S, (p - 1) + (p - 1) * Sᶜ.card := by
        rw [Finset.sum_const, smul_eq_mul]
        calc (p - 1) * (n + 1) = (p - 1) * (S.card + Sᶜ.card) := by rw [hc]
          _ = S.card * (p - 1) + (p - 1) * Sᶜ.card := by ring
      rw [hd]
      exact h2
    · intro x hx
      have he : ∀ j, x j ^ (p - 1) = 0 ∨ x j ^ (p - 1) = 1 := by
        intro j
        by_cases h : x j = 0
        · left
          rw [h, zero_pow hp1]
        · right
          exact ZMod.pow_card_sub_one_eq_one h
      have hpow : ∀ j (k : ℕ), k ≠ 0 → x j ^ ((p - 1) * k) = x j ^ (p - 1) := by
        intro j k hk
        rw [pow_mul]
        rcases he j with h | h
        · rw [h, zero_pow hk]
        · rw [h, one_pow]
      have hev : MvPolynomial.eval x (∑ i : Fin (n + 1),
          ∑ S ∈ (Finset.univ.filter (· < i)).powerset,
            (∏ j ∈ S, -(MvPolynomial.X j) ^ (p - 1)) * MvPolynomial.X i ^ ((p - 1) * Sᶜ.card))
          = ∑ i : Fin (n + 1),
            (∏ j ∈ Finset.univ.filter (· < i), (1 + -(x j ^ (p - 1)))) * x i ^ (p - 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_sum, Finset.prod_one_add, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hi : i ∉ S := fun h => by
          have := Finset.mem_powerset.1 hS h
          simp at this
        have hk : Sᶜ.card ≠ 0 := Finset.card_ne_zero.2 ⟨i, Finset.mem_compl.2 hi⟩
        simp only [map_mul, map_prod, map_neg, map_pow, MvPolynomial.eval_X]
        rw [hpow i _ hk]
      rw [hev]
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 hx
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun i => x i ≠ 0)) id ⟨i₁, by simpa using hi₁⟩
      have hx0 : x i₀ ≠ 0 := (Finset.mem_filter.1 hi₀).2
      have hlt : ∀ j, j < i₀ → x j = 0 := by
        intro j hj
        by_contra h
        exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hj)
      rw [Finset.sum_eq_single i₀]
      · rw [ZMod.pow_card_sub_one_eq_one hx0, mul_one]
        refine Finset.prod_eq_one (fun j hj => ?_)
        rw [hlt j (Finset.mem_filter.1 hj).2, zero_pow hp1, neg_zero, add_zero]
      · intro b _ hb
        rcases lt_or_gt_of_ne hb with h | h
        · rw [hlt b h, zero_pow hp1, mul_zero]
        · have h0 : (∏ j ∈ Finset.univ.filter (· < b), (1 + -(x j ^ (p - 1)))) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, h⟩) ?_
            rw [ZMod.pow_card_sub_one_eq_one hx0, add_neg_cancel]
          rw [h0, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
  obtain ⟨P, hP, hev⟩ := main
  refine ⟨(p - 1) * (n + 1), P, Nat.mul_pos (Nat.pos_of_ne_zero hp1) (Nat.succ_pos n), hP, ?_, ?_⟩
  · rintro rfl
    have h1 := hev (fun _ => 1) (fun h => one_ne_zero (congrFun h 0))
    simp at h1
  · intro x hx
    rw [hev x hx]
    exact one_ne_zero
