import OMAStatements.S_mo_447325

/-!
**First part.** If `C` is determined by its positive functionals, then it is Archimedean (a
positive `f` with `f y + n f x ≥ 0` for all `n` has `f x ≥ 0`) and the positive functionals
separate points (if all of them vanish at `x`, both `x` and `-x` are in `C`, so `x = 0`).

**Second part.** On `ℝ × (ℝ →₀ ℝ)` let `G φ = ∑_{r ≠ 0} √(φ 0 * φ r)` and
`C = {(t, φ) | φ ≥ 0, t ≥ 0, φ 0 ≤ t + G φ}`.

* `G` is superadditive and positively homogeneous on `φ ≥ 0`, so `C` is a pointed cone.
* The coordinates `t` and `φ r` are positive functionals, so positive functionals separate points.
* `C` is Archimedean, because `G (η + n φ) ≤ n G φ + A √n + B`.
* `x₀ = (0, e₀)` is not in `C` (`G e₀ = 0`), but every positive `f` has `f x₀ ≥ 0`: among the
  uncountably many numbers `f (0, e_r)`, infinitely many are below some `m`; for `n` such indices
  `S`, the point `(0, e₀ + n⁻² ∑_{r ∈ S} e_r)` is in `C` (there `G = 1`), which gives
  `f x₀ + m / n ≥ 0`.
-/

open OMA.S_mo_447325

namespace MO447325

/-- The `r`-th term of `G`. -/
noncomputable def g (φ : ℝ →₀ ℝ) (r : ℝ) : ℝ := if r = 0 then 0 else Real.sqrt (φ 0 * φ r)

/-- `G φ = ∑_{r ≠ 0} √(φ 0 * φ r)`. -/
noncomputable def G (φ : ℝ →₀ ℝ) : ℝ := ∑ r ∈ φ.support, g φ r

theorem g_nonneg (φ : ℝ →₀ ℝ) (r : ℝ) : 0 ≤ g φ r := by
  unfold g
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

theorem G_nonneg (φ : ℝ →₀ ℝ) : 0 ≤ G φ := Finset.sum_nonneg fun r _ => g_nonneg φ r

theorem G_eq (φ : ℝ →₀ ℝ) (T : Finset ℝ) (hT : φ.support ⊆ T) : G φ = ∑ r ∈ T, g φ r := by
  unfold G
  refine Finset.sum_subset hT fun r _ hr => ?_
  have h0 : φ r = 0 := Finsupp.notMem_support_iff.mp hr
  unfold g
  split_ifs
  · rfl
  · rw [h0, mul_zero, Real.sqrt_zero]

theorem sqrt_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith

theorem sqrt_superadd {a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    Real.sqrt (a * b) + Real.sqrt (a' * b') ≤ Real.sqrt ((a + a') * (b + b')) := by
  have hx : 0 ≤ Real.sqrt (a * b) + Real.sqrt (a' * b') := by positivity
  rw [← Real.sqrt_sq hx]
  apply Real.sqrt_le_sqrt
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sq_sqrt (mul_nonneg ha' hb')
  have e : Real.sqrt (a * b) * Real.sqrt (a' * b')
      = Real.sqrt (a * b') * Real.sqrt (a' * b) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hb')]
    congr 1
    ring
  have s1 := Real.sq_sqrt (mul_nonneg ha hb')
  have s2 := Real.sq_sqrt (mul_nonneg ha' hb)
  have s3 := sq_nonneg (Real.sqrt (a * b') - Real.sqrt (a' * b))
  nlinarith

theorem G_superadd (φ φ' : ℝ →₀ ℝ) (h : ∀ r, 0 ≤ φ r) (h' : ∀ r, 0 ≤ φ' r) :
    G φ + G φ' ≤ G (φ + φ') := by
  classical
  rw [G_eq φ (φ.support ∪ φ'.support) Finset.subset_union_left,
    G_eq φ' (φ.support ∪ φ'.support) Finset.subset_union_right,
    G_eq (φ + φ') (φ.support ∪ φ'.support) Finsupp.support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  unfold g
  split_ifs
  · simp
  · rw [Finsupp.add_apply, Finsupp.add_apply]
    exact sqrt_superadd (h 0) (h' 0) (h r) (h' r)

theorem G_smul (a : ℝ) (ha : 0 ≤ a) (φ : ℝ →₀ ℝ) : G (a • φ) = a * G φ := by
  rw [G_eq (a • φ) φ.support Finsupp.support_smul, G_eq φ φ.support (Finset.Subset.refl _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold g
  split_ifs
  · rw [mul_zero]
  · rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      show a * φ 0 * (a * φ r) = a * a * (φ 0 * φ r) by ring,
      Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha]

/-- The counterexample cone. -/
noncomputable def cone : Cone ExampleSpace where
  carrier := {x | (∀ r, 0 ≤ x.2 r) ∧ 0 ≤ x.1 ∧ x.2 0 ≤ x.1 + G x.2}
  zero_mem := ⟨fun r => le_rfl, le_rfl, by simp [G]⟩
  add_mem := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun r => add_nonneg (hx1 r) (hy1 r), add_nonneg hx2 hy2, ?_⟩
    have h := G_superadd x.2 y.2 hx1 hy1
    show x.2 0 + y.2 0 ≤ x.1 + y.1 + G (x.2 + y.2)
    linarith
  smul_mem := by
    rintro a x ha ⟨hx1, hx2, hx3⟩
    refine ⟨fun r => mul_nonneg ha (hx1 r), mul_nonneg ha hx2, ?_⟩
    show a * x.2 0 ≤ a * x.1 + G (a • x.2)
    rw [G_smul a ha]
    nlinarith
  pointed := by
    rintro x ⟨hx1, hx2, -⟩ ⟨hy1, hy2, -⟩
    refine Prod.ext ?_ (Finsupp.ext fun r => ?_)
    · have h : 0 ≤ -x.1 := hy2
      show x.1 = 0
      linarith
    · have h : 0 ≤ -x.2 r := hy1 r
      show x.2 r = 0
      linarith [hx1 r]

theorem det_reg {V : Type} [AddCommGroup V] [Module ℝ V] (C : Cone V) (hD : Determines C) :
    Regular C := by
  constructor
  · intro x y h
    refine hD x fun f hf => ?_
    by_contra hneg
    have hfx : f x < 0 := not_le.mp hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (f y / (-(f x)))
    have h1 := hf _ (h n)
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith
  · intro x h
    have hx : x ∈ C.carrier := hD x fun f hf => by rw [h f hf]
    have hnx : -x ∈ C.carrier := hD (-x) fun f hf => by rw [map_neg, h f hf, neg_zero]
    exact C.pointed hx hnx

theorem cone_sep (x : ExampleSpace) (h : ∀ f, Positive cone f → f x = 0) : x = 0 := by
  have h1 := h (LinearMap.fst ℝ ℝ (ℝ →₀ ℝ)) (fun z hz => hz.2.1)
  have h2 : ∀ r : ℝ, x.2 r = 0 := fun r =>
    h ((Finsupp.lapply r).comp (LinearMap.snd ℝ ℝ (ℝ →₀ ℝ))) (fun z hz => hz.1 r)
  exact Prod.ext h1 (Finsupp.ext h2)

theorem term_bound (a b c d n : ℝ) (hn : 0 ≤ n) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (_h1 : 0 ≤ a + n * b) (h2 : 0 ≤ c + n * d) :
    Real.sqrt ((a + n * b) * (c + n * d)) ≤
      n * Real.sqrt (b * d) + Real.sqrt n * (Real.sqrt (|a| * d) + Real.sqrt (b * |c|))
        + Real.sqrt (|a| * |c|) := by
  have ha := le_abs_self a
  have hc := le_abs_self c
  have ha0 := abs_nonneg a
  have hc0 := abs_nonneg c
  have hle : (a + n * b) * (c + n * d)
      ≤ (|a| * |c| + n * (|a| * d)) + (n * (b * |c|) + n * n * (b * d)) := by
    have h3 : (a + n * b) * (c + n * d) ≤ (|a| + n * b) * (|c| + n * d) :=
      mul_le_mul (by linarith) (by linarith) h2 (by positivity)
    linarith [h3, show (|a| + n * b) * (|c| + n * d)
      = (|a| * |c| + n * (|a| * d)) + (n * (b * |c|) + n * n * (b * d)) by ring]
  calc Real.sqrt ((a + n * b) * (c + n * d))
      ≤ Real.sqrt ((|a| * |c| + n * (|a| * d)) + (n * (b * |c|) + n * n * (b * d))) :=
        Real.sqrt_le_sqrt hle
    _ ≤ Real.sqrt (|a| * |c| + n * (|a| * d)) + Real.sqrt (n * (b * |c|) + n * n * (b * d)) :=
        sqrt_add_le _ _ (by positivity) (by positivity)
    _ ≤ (Real.sqrt (|a| * |c|) + Real.sqrt (n * (|a| * d)))
          + (Real.sqrt (n * (b * |c|)) + Real.sqrt (n * n * (b * d))) :=
        add_le_add (sqrt_add_le _ _ (by positivity) (by positivity))
          (sqrt_add_le _ _ (by positivity) (by positivity))
    _ = n * Real.sqrt (b * d) + Real.sqrt n * (Real.sqrt (|a| * d) + Real.sqrt (b * |c|))
          + Real.sqrt (|a| * |c|) := by
        rw [Real.sqrt_mul hn, Real.sqrt_mul hn, Real.sqrt_mul (mul_self_nonneg n),
          Real.sqrt_mul_self hn]
        ring

theorem cone_arch (x y : ExampleSpace) (h : ∀ n : ℕ, y + (n : ℝ) • x ∈ cone.carrier) :
    x ∈ cone.carrier := by
  classical
  have hc1 : ∀ r, 0 ≤ x.2 r := by
    intro r
    by_contra hneg
    have hr : x.2 r < 0 := not_le.mp hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (y.2 r / (-(x.2 r)))
    have h1 : 0 ≤ y.2 r + (n : ℝ) * x.2 r := (h n).1 r
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith
  have hc2 : 0 ≤ x.1 := by
    by_contra hneg
    have hr : x.1 < 0 := not_le.mp hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (y.1 / (-x.1))
    have h1 : 0 ≤ y.1 + (n : ℝ) * x.1 := (h n).2.1
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith
  refine ⟨hc1, hc2, ?_⟩
  by_contra hneg
  have hd : 0 < x.2 0 - x.1 - G x.2 := by linarith [not_le.mp hneg]
  -- the constants of the bound
  have hbound : ∀ n : ℕ, G (y.2 + (n : ℝ) • x.2) ≤ (n : ℝ) * G x.2
      + Real.sqrt n * (∑ r ∈ y.2.support ∪ x.2.support,
          (Real.sqrt (|y.2 0| * x.2 r) + Real.sqrt (x.2 0 * |y.2 r|)))
      + ∑ r ∈ y.2.support ∪ x.2.support, Real.sqrt (|y.2 0| * |y.2 r|) := by
    intro n
    have hsupp : (y.2 + (n : ℝ) • x.2).support ⊆ y.2.support ∪ x.2.support :=
      Finsupp.support_add.trans (Finset.union_subset_union (Finset.Subset.refl _)
        Finsupp.support_smul)
    rw [G_eq _ _ hsupp, G_eq x.2 _ Finset.subset_union_right, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    unfold g
    split_ifs
    · simp only [mul_zero, zero_add]
      positivity
    · exact term_bound (y.2 0) (x.2 0) (y.2 r) (x.2 r) n (Nat.cast_nonneg n) (hc1 0) (hc1 r)
        ((h n).1 0) ((h n).1 r)
  -- a large square contradicts the linear growth
  have key : ∀ m : ℕ, (m : ℝ) * (m : ℝ) * (x.2 0 - x.1 - G x.2) ≤ (y.1 - y.2 0
      + ∑ r ∈ y.2.support ∪ x.2.support, Real.sqrt (|y.2 0| * |y.2 r|))
      + (m : ℝ) * (∑ r ∈ y.2.support ∪ x.2.support,
          (Real.sqrt (|y.2 0| * x.2 r) + Real.sqrt (x.2 0 * |y.2 r|))) := by
    intro m
    have h1 : y.2 0 + ((m * m : ℕ) : ℝ) * x.2 0
        ≤ y.1 + ((m * m : ℕ) : ℝ) * x.1 + G (y.2 + ((m * m : ℕ) : ℝ) • x.2) := (h (m * m)).2.2
    have h2 := hbound (m * m)
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)] at h2
    rw [Nat.cast_mul] at h1
    nlinarith
  set c₁ := y.1 - y.2 0 + ∑ r ∈ y.2.support ∪ x.2.support, Real.sqrt (|y.2 0| * |y.2 r|)
  set A := ∑ r ∈ y.2.support ∪ x.2.support,
    (Real.sqrt (|y.2 0| * x.2 r) + Real.sqrt (x.2 0 * |y.2 r|))
  have hA : 0 ≤ A := Finset.sum_nonneg fun r _ => by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((|c₁| + A + 1) / (x.2 0 - x.1 - G x.2))
  rw [div_lt_iff₀ hd] at hm
  have hm1 : (1 : ℝ) ≤ m := by
    have h0 : (0 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg m)
      rw [this] at hm
      have := abs_nonneg c₁
      nlinarith
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0.ne')
  have hk := key m
  have hc := le_abs_self c₁
  have hcabs := abs_nonneg c₁
  nlinarith

theorem cone_reg : Regular cone := ⟨cone_arch, cone_sep⟩

theorem single_nonneg (r v q : ℝ) (hv : 0 ≤ v) : 0 ≤ Finsupp.single r v q := by
  rw [Finsupp.single_apply]
  split_ifs
  · exact hv
  · exact le_rfl

/-- Value of `e₀ + β ∑_{r ∈ S} e_r` at a point. -/
theorem eval_z (S : Finset ℝ) (β q : ℝ) :
    (Finsupp.single (0 : ℝ) (1 : ℝ) + ∑ r ∈ S, Finsupp.single r β) q
      = (if q = 0 then 1 else 0) + (if q ∈ S then β else 0) := by
  classical
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  congr 1
  · by_cases hq : q = 0
    · rw [if_pos hq, if_pos hq.symm]
    · rw [if_neg hq, if_neg (Ne.symm hq)]
  · simp only [Finsupp.single_apply]
    exact Finset.sum_ite_eq' S q fun _ => β

theorem cone_not_det : ¬ Determines cone := by
  classical
  intro hD
  have hpos : ∀ f : ExampleSpace →ₗ[ℝ] ℝ, Positive cone f →
      0 ≤ f ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ)) := by
    intro f hf
    by_contra hneg
    have hψ0 : f ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ)) < 0 := not_le.mp hneg
    -- infinitely many indices with a common upper bound
    obtain ⟨m, hm⟩ : ∃ m : ℕ, {r : ℝ | f ((0 : ℝ), Finsupp.single r (1 : ℝ)) ≤ m}.Infinite := by
      by_contra hall
      have hfin : ∀ m : ℕ, {r : ℝ | f ((0 : ℝ), Finsupp.single r (1 : ℝ)) ≤ m}.Finite :=
        fun m => by
          by_contra hm
          exact hall ⟨m, hm⟩
      have hcover : (Set.univ : Set ℝ)
          = ⋃ m : ℕ, {r : ℝ | f ((0 : ℝ), Finsupp.single r (1 : ℝ)) ≤ m} := by
        ext r
        simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
        exact exists_nat_ge (f ((0 : ℝ), Finsupp.single r (1 : ℝ)))
      have hcount : (Set.univ : Set ℝ).Countable := by
        rw [hcover]
        exact Set.countable_iUnion fun m => (hfin m).countable
      exact Cardinal.not_countable_real hcount
    obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / (-(f ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ)))))
    rw [div_lt_iff₀ (by linarith)] at hn
    have hn0 : (0 : ℝ) < n := by
      by_contra hcon
      have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg n)
      rw [h0] at hn
      have := Nat.cast_nonneg (α := ℝ) m
      linarith
    obtain ⟨S, hS, hcard⟩ := (hm.sdiff (Set.finite_singleton (0 : ℝ))).exists_subset_card_eq n
    have h0S : (0 : ℝ) ∉ S := fun h => (hS h).2 rfl
    have hSm : ∀ r ∈ S, f ((0 : ℝ), Finsupp.single r (1 : ℝ)) ≤ m := fun r hr => (hS hr).1
    -- the point z = (0, e₀ + n⁻² ∑_{r ∈ S} e_r)
    have hβ : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 2 := by positivity
    have hz : ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ)
        + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) ∈ cone.carrier := by
      refine ⟨fun q => ?_, le_rfl, ?_⟩
      · show 0 ≤ (Finsupp.single (0 : ℝ) (1 : ℝ)
          + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) q
        rw [eval_z]
        positivity
      · show (Finsupp.single (0 : ℝ) (1 : ℝ) + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) 0
          ≤ 0 + G (Finsupp.single (0 : ℝ) (1 : ℝ)
            + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2))
        have hsupp : (Finsupp.single (0 : ℝ) (1 : ℝ)
            + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)).support ⊆ insert 0 S := by
          intro q hq
          by_contra hq'
          have hq0 : q ≠ 0 := fun h => hq' (h ▸ Finset.mem_insert_self _ _)
          have hqS : q ∉ S := fun h => hq' (Finset.mem_insert_of_mem h)
          refine Finsupp.mem_support_iff.mp hq ?_
          rw [eval_z, if_neg hq0, if_neg hqS, add_zero]
        have hG : G (Finsupp.single (0 : ℝ) (1 : ℝ)
            + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) = 1 := by
          rw [G_eq _ _ hsupp, Finset.sum_insert h0S]
          have hg0 : g (Finsupp.single (0 : ℝ) (1 : ℝ)
              + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) 0 = 0 := if_pos rfl
          have hgr : ∀ r ∈ S, g (Finsupp.single (0 : ℝ) (1 : ℝ)
              + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2)) r = (n : ℝ)⁻¹ := by
            intro r hr
            have hr0 : r ≠ 0 := fun h => h0S (h ▸ hr)
            unfold g
            rw [if_neg hr0, eval_z, eval_z, if_pos rfl, if_neg h0S, if_neg hr0, if_pos hr,
              add_zero, zero_add, one_mul, Real.sqrt_sq (by positivity)]
          rw [hg0, zero_add, Finset.sum_congr rfl hgr, Finset.sum_const, hcard, nsmul_eq_mul,
            mul_inv_cancel₀ hn0.ne']
        rw [hG, eval_z, if_pos rfl, if_neg h0S]
        norm_num
    have hfz := hf _ hz
    have hsplit : ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ)
        + ∑ r ∈ S, Finsupp.single r (((n : ℝ)⁻¹) ^ 2))
        = ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ))
          + ∑ r ∈ S, (((n : ℝ)⁻¹) ^ 2) • ((0 : ℝ), Finsupp.single r (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [hsplit, map_add, map_sum] at hfz
    simp only [map_smul, smul_eq_mul] at hfz
    rw [← Finset.mul_sum] at hfz
    have hsum : ∑ r ∈ S, f ((0 : ℝ), Finsupp.single r (1 : ℝ)) ≤ (n : ℝ) * m := by
      have h1 := Finset.sum_le_sum hSm
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    have h2 : ((n : ℝ)⁻¹) ^ 2 * ∑ r ∈ S, f ((0 : ℝ), Finsupp.single r (1 : ℝ))
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * m) := mul_le_mul_of_nonneg_left hsum hβ
    have h3 : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * m) = (m : ℝ) / n := by
      field_simp
    have h4 : (m : ℝ) / n < -(f ((0 : ℝ), Finsupp.single (0 : ℝ) (1 : ℝ))) := by
      rw [div_lt_iff₀ hn0]
      linarith
    linarith
  have hx0 := hD _ hpos
  have h3 : (Finsupp.single (0 : ℝ) (1 : ℝ)) 0 ≤ 0 + G (Finsupp.single (0 : ℝ) (1 : ℝ)) :=
    hx0.2.2
  have hG : G (Finsupp.single (0 : ℝ) (1 : ℝ)) = 0 := by
    rw [G_eq _ {0} Finsupp.support_single_subset, Finset.sum_singleton]
    exact if_pos rfl
  rw [hG, Finsupp.single_eq_same] at h3
  norm_num at h3

end MO447325

theorem OMA.solution : type_of% @OMA.S_mo_447325.main :=
  ⟨fun _ _ _ C hD => MO447325.det_reg C hD, MO447325.cone, MO447325.cone_reg,
    MO447325.cone_not_det⟩
