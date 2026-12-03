import OMAStatements.S_mo_277056
import Mathlib

/-!
Write T S i for the sum over x of character S x times the bit x i. Flipping a bit k of S
negates the character, so T S i = 0 as soon as S contains some k different from i, and
T {i} i = -2^n/2. The measurement is a combination of the T S i, which gives parts 1 and 2;
counting the finsets of card at least 2 gives part 3, and n / (2^n - 1) tends to 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277056.main := by
  have F0 : ∀ (n : ℕ) (S : Finset (Fin n)) (x : Fin n → Bool),
      OMA.S_mo_277056.character S x = ∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1) := by
    intro n S x
    simp only [OMA.S_mo_277056.character]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have Finv : ∀ (n : ℕ) (k : Fin n),
      Function.Involutive (fun x : Fin n → Bool => Function.update x k (!x k)) := by
    intro n k x
    simp
  have F1 : ∀ (n : ℕ) (S : Finset (Fin n)) (k : Fin n) (x : Fin n → Bool), k ∈ S →
      OMA.S_mo_277056.character S (Function.update x k (!x k))
        = - OMA.S_mo_277056.character S x := by
    intro n S k x hk
    rw [F0, F0, ← Finset.mul_prod_erase S _ hk, ← Finset.mul_prod_erase S _ hk]
    have h : ∏ j ∈ S.erase k, (if Function.update x k (!x k) j = true then (-1:ℝ) else 1)
        = ∏ j ∈ S.erase k, (if x j = true then (-1:ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h, Function.update_self]
    cases x k <;> simp
  have F2 : ∀ (n : ℕ) (S : Finset (Fin n)) (i k : Fin n), k ∈ S → k ≠ i →
      ∑ x : Fin n → Bool, OMA.S_mo_277056.character S x * (if x i = true then (1:ℝ) else 0)
        = 0 := by
    intro n S i k hk hki
    have h := Fintype.sum_bijective _ (Finv n k).bijective
      (fun x : Fin n → Bool =>
        -(OMA.S_mo_277056.character S x * (if x i = true then (1:ℝ) else 0)))
      (fun x : Fin n → Bool =>
        OMA.S_mo_277056.character S x * (if x i = true then (1:ℝ) else 0))
      (fun x => by
        rw [F1 n S k x hk, Function.update_of_ne hki.symm, neg_mul])
    rw [Finset.sum_neg_distrib] at h
    linarith
  have F3 : ∀ (n : ℕ) (i : Fin n),
      ∑ x : Fin n → Bool, OMA.S_mo_277056.character {i} x * (if x i = true then (1:ℝ) else 0)
        = -(2:ℝ) ^ n / 2 := by
    intro n i
    have hc : ∀ x : Fin n → Bool,
        OMA.S_mo_277056.character {i} x * (if x i = true then (1:ℝ) else 0)
          = -(if x i = true then (1:ℝ) else 0) := by
      intro x
      rw [F0, Finset.prod_singleton]
      cases x i <;> simp
    have hone : ∀ x : Fin n → Bool,
        ((if x i = true then (1:ℝ) else 0) + (if x i = true then (0:ℝ) else 1)) = 1 := by
      intro x
      cases x i <;> simp
    have hsum : ∑ x : Fin n → Bool,
        ((if x i = true then (1:ℝ) else 0) + (if x i = true then (0:ℝ) else 1)) = (2:ℝ) ^ n := by
      rw [Finset.sum_congr rfl (fun x _ => hone x)]
      simp
    have heq := Fintype.sum_bijective _ (Finv n i).bijective
      (fun x : Fin n → Bool => (if x i = true then (1:ℝ) else 0))
      (fun x : Fin n → Bool => (if x i = true then (0:ℝ) else 1))
      (fun x => by
        rw [Function.update_self]
        cases x i <;> simp)
    rw [Finset.sum_add_distrib] at hsum
    rw [Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_neg_distrib]
    linarith
  have F4 : ∀ (n : ℕ) (S : Finset (Fin n)), OMA.S_mo_277056.measurement S =
      (∑ i : Fin n, (2:ℝ) ^ i.val * ∑ x : Fin n → Bool,
        OMA.S_mo_277056.character S x * (if x i = true then (1:ℝ) else 0))
        / ((2:ℝ) ^ n - 1) / (2:ℝ) ^ n := by
    intro n S
    unfold OMA.S_mo_277056.measurement
    congr 1
    have hidx : ∀ x : Fin n → Bool, OMA.S_mo_277056.ramp x
        = (∑ i : Fin n, (2:ℝ) ^ i.val * (if x i = true then (1:ℝ) else 0)) / ((2:ℝ) ^ n - 1) := by
      intro x
      unfold OMA.S_mo_277056.ramp OMA.S_mo_277056.index
      congr 1
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    calc ∑ x : Fin n → Bool, OMA.S_mo_277056.character S x * OMA.S_mo_277056.ramp x
        = ∑ x : Fin n → Bool, ∑ i : Fin n, OMA.S_mo_277056.character S x
            * ((2:ℝ) ^ i.val * (if x i = true then (1:ℝ) else 0)) / ((2:ℝ) ^ n - 1) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hidx, Finset.sum_div, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i : Fin n, ∑ x : Fin n → Bool, OMA.S_mo_277056.character S x
            * ((2:ℝ) ^ i.val * (if x i = true then (1:ℝ) else 0)) / ((2:ℝ) ^ n - 1) :=
          Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          ring
  have P1 : ∀ (n : ℕ) (i : Fin n), OMA.S_mo_277056.measurement ({i} : Finset (Fin n))
      = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
    intro n i
    rw [F4, Finset.sum_eq_single i
      (fun j _ hji => by rw [F2 n {i} j i (Finset.mem_singleton_self i) (Ne.symm hji), mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), F3]
    have h2 : (2:ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    by_cases hD : (2:ℝ) ^ n - 1 = 0
    · rw [hD]
      simp
    · rw [div_div, div_eq_div_iff (mul_ne_zero hD h2) (mul_ne_zero two_ne_zero hD)]
      ring
  have P2 : ∀ (n : ℕ) (S : Finset (Fin n)), 2 ≤ S.card → OMA.S_mo_277056.measurement S = 0 := by
    intro n S hS
    rw [F4, Finset.sum_eq_zero, zero_div, zero_div]
    intro i _
    obtain ⟨k, hk, hki⟩ := Finset.exists_mem_ne hS i
    rw [F2 n S i k hk hki, mul_zero]
  have P3 : ∀ n : ℕ, 0 < n →
      OMA.S_mo_277056.zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
    intro n hn
    have h2 : (2:ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    have hD : (0:ℝ) < (2:ℝ) ^ n - 1 := by linarith
    have hfilt : ∀ (inst : DecidablePred fun S : Finset (Fin n) =>
        S.Nonempty ∧ OMA.S_mo_277056.measurement S = 0),
        @Finset.filter _ (fun S : Finset (Fin n) => S.Nonempty ∧ OMA.S_mo_277056.measurement S = 0)
          inst Finset.univ = Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card := by
      intro inst
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hm⟩
        by_contra hlt
        rw [not_le] at hlt
        have h1 : S.card = 1 := by
          have := Finset.card_pos.mpr hne
          omega
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        rw [P1] at hm
        have hpos : (0:ℝ) < 2 ^ i.val := by positivity
        have hneg : -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith
      · intro h
        exact ⟨Finset.card_pos.mp (by omega), P2 n S h⟩
    have hcompl : (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card)
        = insert ∅ (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro h
        rw [not_le] at h
        have h01 : S.card = 0 ∨ S.card = 1 := by omega
        rcases h01 with h0 | h1
        · left
          exact Finset.card_eq_zero.mp h0
        · right
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
      (fun S : Finset (Fin n) => 2 ≤ S.card)
    rw [hcompl, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      Finset.singleton_injective, Finset.card_univ, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin] at hcard
    · have hc : ((Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card : ℝ)
          = (2:ℝ) ^ n - n - 1 := by
        have := congrArg (Nat.cast : ℕ → ℝ) hcard
        push_cast at this
        linarith
      unfold OMA.S_mo_277056.zeroFraction
      rw [hfilt, hc, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD.ne']
      ring
    · simp
  have hlim : Tendsto (fun n : ℕ => (n:ℝ) / ((2:ℝ) ^ n - 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1:ℝ) < 2)
    have h1 : Tendsto (fun n : ℕ => 2 * ((n:ℝ) ^ 1 / 2 ^ n)) atTop (𝓝 0) := by
      have := h0.const_mul 2
      rwa [mul_zero] at this
    apply squeeze_zero' _ _ h1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h2 : (2:ℝ) ≤ 2 ^ n := by
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
      exact div_nonneg (Nat.cast_nonneg n) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h2 : (2:ℝ) ≤ 2 ^ n := by
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
      rw [pow_one, mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sub_nonneg.mpr h2)]
  have h3 : Tendsto (fun n : ℕ => 1 - (n:ℝ) / ((2:ℝ) ^ n - 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hlim
    rwa [sub_zero] at this
  refine ⟨P1, P2, P3, ?_⟩
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (P3 n hn).symm
