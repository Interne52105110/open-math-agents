import OMAStatements.S_mo_141774

/-!
# Putnam 2009 A5: the product of the orders of the elements is never `2 ^ 2009`

Suppose the product is `2 ^ 2009`. Every order is `2 ^ e x` and `∑ e x = 2009`. With
`t k` the number of solutions of `x ^ (2 ^ k) = 1` and `N = |G|`, counting the pairs `(x, k)` with
`k < e x` gives `2009 = ∑_{k < 2009} (N - t k)`.

The sets `T k = {x | x ^ (2 ^ k) = 1}` are subgroups, so `t k ∣ t (k + 1)`; squaring maps
`T (k + 1)` to `T k` with fibres of size at most `t 1`, so `t (k + 1) ≤ t 1 · t k`; if
`T (k + 1) = T k` then the sequence is constant from `k` on; `t 0 = 1`, `t 2009 = N`, and `t 1` is
a power of `2`.

All the terms with `k ≥ 1` of the sum are multiples of `t 1`, and so is `N`, hence `t 1 ∣ 2010`
and `t 1 ≤ 2`. If `t 1 = 1` the group is trivial and the sum is `0`. If `t 1 = 2`, then
`t k = 2 ^ k` up to the first index `n` where the sequence stops growing, `N = 2 ^ n`, and the sum
is `(n - 1) 2 ^ n + 1`; but `(n - 1) 2 ^ n = 2008` has no solution.
-/

namespace MO141774

theorem geom (m : ℕ) :
    ∀ n, n ≤ m → ∑ k ∈ Finset.range n, (2 ^ m - 2 ^ k) + (2 ^ n - 1) = n * 2 ^ m := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro h
    have h1 := ih (by omega)
    rw [Finset.sum_range_succ]
    have h2 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h4 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h5 : (n + 1) * 2 ^ m = n * 2 ^ m + 2 ^ m := by ring
    rw [h3, h5]
    omega

/-- The arithmetic core. -/
theorem arith (N : ℕ) (t : ℕ → ℕ) (h0 : t 0 = 1) (hN : ∀ k, 2009 ≤ k → t k = N)
    (hmono : ∀ k, t k ≤ t (k + 1)) (hdvd : ∀ k, t k ∣ t (k + 1))
    (hF : ∀ k, t (k + 1) ≤ t 1 * t k)
    (hstab : ∀ k, t (k + 1) = t k → ∀ l, k ≤ l → t l = t k)
    (hpow1 : ∃ j, t 1 = 2 ^ j)
    (hsum : ∑ k ∈ Finset.range 2009, (N - t k) = 2009) : False := by
  have hchain : ∀ k l, k ≤ l → t k ∣ t l := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact dvd_rfl
    | succ l _ ih => exact ih.trans (hdvd l)
  have hmonoc : ∀ k l, k ≤ l → t k ≤ t l := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact ih.trans (hmono l)
  have hN9 : t 2009 = N := hN 2009 le_rfl
  have hpos : ∀ k, 1 ≤ t k := fun k => by
    rw [← h0]
    exact hmonoc 0 k (Nat.zero_le k)
  have hN1 : 1 ≤ N := by
    rw [← hN9]
    exact hpos 2009
  have h1N : t 1 ∣ N := by
    rw [← hN9]
    exact hchain 1 2009 (by norm_num)
  -- `t 1` divides `2010`
  have hd1 : t 1 ∣ 2010 := by
    have hs := Finset.sum_range_succ' (fun k => N - t k) 2008
    have hs' : ∑ k ∈ Finset.range 2008, (N - t (k + 1)) + (N - t 0) = 2009 := hs.symm.trans hsum
    have hdS : t 1 ∣ ∑ k ∈ Finset.range 2008, (N - t (k + 1)) :=
      Finset.dvd_sum (fun k _ => Nat.dvd_sub h1N (hchain 1 (k + 1) (by omega)))
    obtain ⟨c, hc⟩ := hdS
    obtain ⟨d, hd⟩ := h1N
    rw [hc, h0] at hs'
    refine ⟨c + d, ?_⟩
    rw [mul_add]
    omega
  obtain ⟨j, hj⟩ := hpow1
  have hj1 : j ≤ 1 := by
    by_contra hcon
    have h4 : 4 ∣ t 1 := by
      rw [hj]
      exact pow_dvd_pow 2 (by omega : 2 ≤ j)
    have h5 := h4.trans hd1
    omega
  have hcase : t 1 = 1 ∨ t 1 = 2 := by
    interval_cases j
    · left
      rw [hj, pow_zero]
    · right
      rw [hj, pow_one]
  rcases hcase with ht1 | ht1
  · -- trivial group
    have h10 : t (0 + 1) = t 0 := by rw [h0]; exact ht1
    have hall := hstab 0 h10
    have hNone : N = 1 := by rw [← hN9, hall 2009 (by norm_num), h0]
    have hz : ∑ k ∈ Finset.range 2009, (N - t k) = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hNone, hall k (Nat.zero_le k), h0, Nat.sub_self])
    omega
  · have hex : ∃ k, t (k + 1) = t k := ⟨2009, by rw [hN 2010 (by norm_num), hN9]⟩
    obtain ⟨n, hn, hmin⟩ : ∃ n, t (n + 1) = t n ∧ ∀ k, k < n → t (k + 1) ≠ t k :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hn9 : n ≤ 2009 := by
      by_contra hcon
      exact hmin 2009 (by omega) (by rw [hN 2010 (by norm_num), hN9])
    have hlt : ∀ k, k < n → t (k + 1) = 2 * t k := by
      intro k hk
      have hne := hmin k hk
      have h2 := hF k
      rw [ht1] at h2
      obtain ⟨c, hc⟩ := hdvd k
      have htk := hpos k
      have hc2 : c = 2 := by
        have hc0 : c ≠ 0 := by
          rintro rfl
          have := hpos (k + 1)
          rw [hc, mul_zero] at this
          omega
        have hc1 : c ≠ 1 := by
          rintro rfl
          rw [mul_one] at hc
          exact hne hc
        have hcle : c ≤ 2 := by
          rw [hc, mul_comm] at h2
          exact Nat.le_of_mul_le_mul_right h2 htk
        omega
      rw [hc, hc2, mul_comm]
    have hpow : ∀ k, k ≤ n → t k = 2 ^ k := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [h0, pow_zero]
      | succ k ih =>
        intro hk
        rw [hlt k (by omega), ih (by omega), pow_succ, mul_comm]
    have hafter : ∀ l, n ≤ l → t l = 2 ^ n := fun l hl =>
      (hstab n hn l hl).trans (hpow n le_rfl)
    have hNn : N = 2 ^ n := by
      rw [← hN9]
      exact hafter 2009 hn9
    have hsum2 : ∑ k ∈ Finset.range n, (2 ^ n - 2 ^ k) = 2009 := by
      rw [← hsum, hNn]
      have hsub : Finset.range n ⊆ Finset.range 2009 := Finset.range_subset_range.mpr hn9
      rw [← Finset.sum_subset hsub (f := fun k => 2 ^ n - t k)]
      · exact Finset.sum_congr rfl
          (fun k hk => by rw [hpow k (Finset.mem_range.mp hk).le])
      · intro k _ hk
        rw [Finset.mem_range, not_lt] at hk
        rw [hafter k hk, Nat.sub_self]
    have hg := geom n n le_rfl
    rw [hsum2] at hg
    have h6 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> omega
    · have h5 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
      have h7 : 9 * 2 ^ n ≤ n * 2 ^ n := Nat.mul_le_mul_right _ h
      omega

/-- The solutions of `x ^ (2 ^ k) = 1`. -/
noncomputable def T (G : Type*) [CommGroup G] [Fintype G] (k : ℕ) : Finset G := by
  classical exact Finset.univ.filter (fun x : G => x ^ (2 ^ k) = 1)

variable {G : Type*} [CommGroup G] [Fintype G]

theorem mem_T (k : ℕ) (x : G) : x ∈ T G k ↔ x ^ (2 ^ k) = 1 := by
  classical
  simp [T]

theorem T_sub (k : ℕ) : T G k ⊆ T G (k + 1) := by
  intro x hx
  rw [mem_T] at hx ⊢
  rw [pow_succ, pow_mul, hx, one_pow]

theorem T_zero : (T G 0).card = 1 := by
  have h : T G 0 = {1} := by
    ext x
    rw [mem_T, Finset.mem_singleton, pow_zero, pow_one]
  rw [h, Finset.card_singleton]

theorem T_top (hord : ∀ x : G, orderOf x ∣ 2 ^ 2009) (k : ℕ) (hk : 2009 ≤ k) :
    (T G k).card = Fintype.card G := by
  have h : T G k = Finset.univ := by
    ext x
    rw [mem_T]
    simp only [Finset.mem_univ, iff_true]
    exact orderOf_dvd_iff_pow_eq_one.mp ((hord x).trans (pow_dvd_pow 2 hk))
  rw [h, Finset.card_univ]

theorem card_ker (k : ℕ) :
    Nat.card ((powMonoidHom (2 ^ k) : G →* G).ker) = (T G k).card := by
  apply Nat.subtype_card
  intro x
  rw [mem_T, MonoidHom.mem_ker, powMonoidHom_apply]

theorem T_dvd (k : ℕ) : (T G k).card ∣ (T G (k + 1)).card := by
  rw [← card_ker, ← card_ker]
  apply Subgroup.card_dvd_of_le
  intro x hx
  rw [MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
  rw [pow_succ, pow_mul, hx, one_pow]

theorem T_F (k : ℕ) : (T G (k + 1)).card ≤ (T G 1).card * (T G k).card := by
  classical
  have h1 : (T G (k + 1)).card
      ≤ (T G 1).card * ((T G (k + 1)).image (fun x : G => x ^ 2)).card := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.card_le_card_of_injOn (fun x => x * x0⁻¹)
    · intro x hx
      have hx2 : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2
      show x * x0⁻¹ ∈ T G 1
      rw [mem_T, pow_one, mul_pow, inv_pow, hx2, mul_inv_cancel]
    · intro x _ y _ hxy
      exact mul_right_cancel hxy
  refine h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_T] at hx ⊢
  rw [← pow_mul, ← pow_succ']
  exact hx

theorem T_stab1 (k : ℕ) (h : T G (k + 1) = T G k) : T G (k + 2) = T G (k + 1) := by
  apply Finset.Subset.antisymm _ (T_sub (k + 1))
  intro x hx
  have h2 : x ^ 2 ∈ T G (k + 1) := by
    rw [mem_T] at hx ⊢
    rw [← pow_mul, ← pow_succ']
    exact hx
  rw [h, mem_T, ← pow_mul, ← pow_succ'] at h2
  rw [mem_T]
  exact h2

theorem T_stab (k : ℕ) (h : (T G (k + 1)).card = (T G k).card) (l : ℕ) (hl : k ≤ l) :
    (T G l).card = (T G k).card := by
  have h0 : T G (k + 1) = T G k :=
    (Finset.eq_of_subset_of_card_le (T_sub k) h.le).symm
  have hall : ∀ l, k ≤ l → T G (l + 1) = T G l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact h0
    | succ l _ ih => exact T_stab1 l ih
  have hall2 : ∀ l, k ≤ l → T G l = T G k := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih => rw [hall l hl, ih]
  rw [hall2 l hl]

theorem T_pow1 : ∃ j, (T G 1).card = 2 ^ j := by
  rw [← card_ker]
  have hp : IsPGroup 2 ((powMonoidHom (2 ^ 1) : G →* G).ker) := by
    intro g
    refine ⟨1, Subtype.ext ?_⟩
    have h := g.2
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at h
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact h
  exact IsPGroup.iff_card.mp hp

theorem T_sum (hprod : ∏ x : G, orderOf x = 2 ^ 2009) :
    ∑ k ∈ Finset.range 2009, (Fintype.card G - (T G k).card) = 2009 := by
  classical
  have hord : ∀ x : G, orderOf x ∣ 2 ^ 2009 := fun x => by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  choose e he_le he using fun x : G => (Nat.dvd_prime_pow Nat.prime_two).mp (hord x)
  have hsum_e : ∑ x : G, e x = 2009 := by
    have h1 : ∏ x : G, orderOf x = 2 ^ ∑ x : G, e x := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl (fun x _ => he x)
    rw [hprod] at h1
    exact (Nat.pow_right_injective (le_refl 2) h1).symm
  have hmem : ∀ k (x : G), x ∈ T G k ↔ e x ≤ k := by
    intro k x
    rw [mem_T, ← orderOf_dvd_iff_pow_eq_one, he x, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  have hcount : ∀ k, Fintype.card G - (T G k).card = ∑ x : G, if k < e x then 1 else 0 := by
    intro k
    rw [← Finset.card_filter]
    have h2 : (Finset.univ.filter (fun x : G => k < e x)) = Finset.univ \ T G k := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hmem, not_le]
    rw [h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [Finset.sum_congr rfl (fun k _ => hcount k), Finset.sum_comm]
  refine Eq.trans ?_ hsum_e
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.card_filter]
  have h3 : (Finset.range 2009).filter (fun k => k < e x) = Finset.range (e x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have := he_le x
    omega
  rw [h3, Finset.card_range]

end MO141774

theorem OMA.solution : type_of% @OMA.S_mo_141774.main := by
  intro G _ _ hprod
  have hord : ∀ x : G, orderOf x ∣ 2 ^ 2009 := fun x => by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
  exact MO141774.arith (Fintype.card G) (fun k => (MO141774.T G k).card) MO141774.T_zero
    (fun k hk => MO141774.T_top hord k hk) (fun k => Finset.card_le_card (MO141774.T_sub k))
    MO141774.T_dvd MO141774.T_F MO141774.T_stab MO141774.T_pow1 (MO141774.T_sum hprod)
