import OMAStatements.S_mo_442724
import Mathlib

/-!
The partial derivatives are `ux = x (x^2 - 1 - 3 y^2)` and `uy = y (9 - 3 x^2 + y^2)`, so the
Laplacian is `8`. On `K = {x^2 + y^2 <= 4, u <= 1}` (closed, contains `closure U`) one has
`x^2 <= 3`, hence `4 u >= (x^2 - 1)^2 + 1 >= 1`. On the circle `x^2 + y^2 = 4` one has `u > 1`, so
the frontier is where `u = 1`. Critical points in `K` are `(0,0)` and `(±1,0)`, none with `u = 1`.
`U` is connected: each point joins the origin by a vertical then a horizontal segment. The critical
set projects onto `{0, ±1}` under `Prod.fst`, which misses `1/2`, so it is not preconnected.
-/

open OMA.S_mo_442724 in
theorem OMA.solution : type_of% @OMA.S_mo_442724.main := by
  have key4 : ∀ A B t : ℝ, HasDerivAt (fun s : ℝ => (A + B * s ^ 2 + s ^ 4) / 4)
      ((2 * B * t + 4 * t ^ 3) / 4) t := by
    intro A B t
    have h := (((hasDerivAt_const t A).add ((hasDerivAt_pow 2 t).const_mul B)).add
      (hasDerivAt_pow 4 t)).div_const 4
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl]
    simp only [Nat.cast_ofNat, pow_one]
    ring
  have key3 : ∀ C t : ℝ, HasDerivAt (fun s : ℝ => (C * s + 4 * s ^ 3) / 4)
      ((C + 12 * t ^ 2) / 4) t := by
    intro C t
    have h := (((hasDerivAt_id' t).const_mul C).add ((hasDerivAt_pow 3 t).const_mul 4)).div_const 4
    refine h.congr_deriv ?_
    rw [show (3 : ℕ) - 1 = 2 from rfl]
    simp only [Nat.cast_ofNat, mul_one]
    ring
  have hux : ∀ a b : ℝ, ux (a, b) = (2 * (-2 - 6 * b ^ 2) * a + 4 * a ^ 3) / 4 := by
    intro a b
    have hf : (fun t => u (t, b)) =
        fun s : ℝ => ((2 + 18 * b ^ 2 + b ^ 4) + (-2 - 6 * b ^ 2) * s ^ 2 + s ^ 4) / 4 := by
      funext s
      simp only [u]
      ring
    show deriv (fun t => u (t, b)) a = _
    rw [hf]
    exact (key4 _ _ a).deriv
  have huy : ∀ a b : ℝ, uy (a, b) = (2 * (18 - 6 * a ^ 2) * b + 4 * b ^ 3) / 4 := by
    intro a b
    have hf : (fun t => u (a, t)) =
        fun s : ℝ => ((2 - 2 * a ^ 2 + a ^ 4) + (18 - 6 * a ^ 2) * s ^ 2 + s ^ 4) / 4 := by
      funext s
      simp only [u]
      ring
    show deriv (fun t => u (a, t)) b = _
    rw [hf]
    exact (key4 _ _ b).deriv
  have hlap : ∀ p, lap p = 8 := by
    rintro ⟨a, b⟩
    have h1 : (fun t => ux (t, b)) = fun s : ℝ => (2 * (-2 - 6 * b ^ 2) * s + 4 * s ^ 3) / 4 := by
      funext s
      exact hux s b
    have h2 : (fun t => uy (a, t)) = fun s : ℝ => (2 * (18 - 6 * a ^ 2) * s + 4 * s ^ 3) / 4 := by
      funext s
      exact huy a s
    show deriv (fun t => ux (t, b)) a + deriv (fun t => uy (a, t)) b = 8
    rw [h1, h2, (key3 _ a).deriv, (key3 _ b).deriv]
    ring
  have hcd : ContDiff ℝ ⊤ u := by
    show ContDiff ℝ ⊤ (fun p : ℝ × ℝ =>
      (2 - 2 * p.1 ^ 2 + 18 * p.2 ^ 2 + p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) / 4)
    fun_prop
  have hcu : Continuous u := hcd.continuous
  have hUo : IsOpen U := by
    have : U = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 4} ∩ {p | u p < 1} :=
      Set.ext fun _ => Iff.rfl
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt hcu continuous_const)
  have hclK : closure U ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ u p ≤ 1} := by
    refine closure_minimal ?_ ?_
    · intro p hp
      exact ⟨hp.1.le, hp.2.le⟩
    have : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ u p ≤ 1} =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4} ∩ {p | u p ≤ 1} := Set.ext fun _ => Iff.rfl
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le hcu continuous_const)
  have hKcpt : IsCompact (closure U) := by
    apply (isCompact_Icc (a := ((-2 : ℝ), (-2 : ℝ))) (b := ((2 : ℝ), (2 : ℝ)))).of_isClosed_subset
      isClosed_closure
    intro p hp
    obtain ⟨hr, -⟩ := hclK hp
    exact ⟨⟨(by nlinarith [sq_nonneg p.2] : (-2 : ℝ) ≤ p.1),
      (by nlinarith [sq_nonneg p.1] : (-2 : ℝ) ≤ p.2)⟩,
      ⟨(by nlinarith [sq_nonneg p.2] : p.1 ≤ 2), (by nlinarith [sq_nonneg p.1] : p.2 ≤ 2)⟩⟩
  have hx3 : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 4 →
      (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 ≤ 1 → a ^ 2 ≤ 3 := by
    intro a b hr hu
    by_contra h
    rw [not_le] at h
    nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hr), sq_nonneg (a ^ 2 - 22 / 7),
      sq_nonneg (b ^ 2)]
  have hcirc : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 4 →
      1 < (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 := by
    intro a b h
    have h1 : a ^ 2 = 4 - b ^ 2 := by linarith
    have h2 : a ^ 4 = (4 - b ^ 2) ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h1]
    have h3 : a ^ 2 * b ^ 2 = (4 - b ^ 2) * b ^ 2 := by rw [h1]
    nlinarith [sq_nonneg (b ^ 2 - 3 / 4)]
  have hlow : ∀ a b : ℝ, a ^ 2 ≤ 3 →
      1 / 4 ≤ (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 := by
    intro a b h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg b), sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2)]
  have hcritK : ∀ a b : ℝ, a ^ 2 ≤ 3 → crit (a, b) → b = 0 ∧ (a = 0 ∨ a ^ 2 = 1) := by
    intro a b h hc
    obtain ⟨h1, h2⟩ : ux (a, b) = 0 ∧ uy (a, b) = 0 := hc
    rw [hux] at h1
    rw [huy] at h2
    have hb : b = 0 := by
      have h3 : b * (18 - 6 * a ^ 2 + 2 * b ^ 2) = 0 := by linear_combination 2 * h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · have h5 : b ^ 2 = 0 := by nlinarith [sq_nonneg b]
        exact (pow_eq_zero_iff two_ne_zero).1 h5
    subst hb
    refine ⟨rfl, ?_⟩
    have h3 : a * (a ^ 2 - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (by linarith)
  have h00U : ((0 : ℝ), (0 : ℝ)) ∈ U := by
    refine ⟨?_, ?_⟩
    · norm_num
    · norm_num [u]
  have h10U : ((1 : ℝ), (0 : ℝ)) ∈ U := by
    refine ⟨?_, ?_⟩
    · norm_num
    · norm_num [u]
  have hc00 : crit ((0 : ℝ), (0 : ℝ)) := by
    show ux (0, 0) = 0 ∧ uy (0, 0) = 0
    rw [hux, huy]
    norm_num
  have hc10 : crit ((1 : ℝ), (0 : ℝ)) := by
    show ux (1, 0) = 0 ∧ uy (1, 0) = 0
    rw [hux, huy]
    norm_num
  have hu10 : u (1, 0) = 1 / 4 := by norm_num [u]
  have hne : u (0, 0) ≠ u (1, 0) := by norm_num [u]
  have hmin : ∀ p ∈ closure U, u (1, 0) ≤ u p := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hr, hu⟩ : a ^ 2 + b ^ 2 ≤ 4 ∧
        (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 ≤ 1 := hclK hp
    rw [hu10]
    exact hlow a b (hx3 a b hr hu)
  have hpos : ∀ p ∈ closure U, 0 < u p ∧ u p ≤ 1 := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hr, hu⟩ : a ^ 2 + b ^ 2 ≤ 4 ∧
        (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 ≤ 1 := hclK hp
    have := hlow a b (hx3 a b hr hu)
    refine ⟨?_, hu⟩
    change 0 < (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4
    linarith
  have hfr : ∀ p ∈ frontier U, u p = 1 ∧ ¬ crit p := by
    rintro ⟨a, b⟩ hp
    rw [hUo.frontier_eq] at hp
    obtain ⟨hpc, hpU⟩ := hp
    obtain ⟨hr, hu⟩ : a ^ 2 + b ^ 2 ≤ 4 ∧
        (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 ≤ 1 := hclK hpc
    have ha3 := hx3 a b hr hu
    have hr' : a ^ 2 + b ^ 2 < 4 :=
      lt_of_le_of_ne hr (fun h => absurd hu (not_le.2 (hcirc a b h)))
    have hu1 : u (a, b) = 1 := by
      refine le_antisymm hu ?_
      by_contra h
      exact hpU ⟨hr', not_le.1 h⟩
    refine ⟨hu1, fun hc => ?_⟩
    obtain ⟨rfl, h | h⟩ := hcritK a b ha3 hc
    · subst h
      norm_num [u] at hu1
    · change (2 - 2 * a ^ 2 + 18 * 0 ^ 2 + a ^ 4 - 6 * a ^ 2 * 0 ^ 2 + 0 ^ 4) / 4 = 1 at hu1
      have h4 : a ^ 4 = 1 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h]; norm_num
      nlinarith
  have hUc : IsConnected U := by
    refine ⟨⟨(0, 0), h00U⟩, ?_⟩
    refine isPreconnected_of_forall (0, 0) ?_
    rintro ⟨a, b⟩ hy
    obtain ⟨hr, hu⟩ : a ^ 2 + b ^ 2 < 4 ∧
        (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 < 1 := hy
    have ha3 := hx3 a b hr.le hu.le
    refine ⟨((fun s : ℝ => (a, s * b)) '' Set.Icc 0 1) ∪
      ((fun s : ℝ => (s * a, (0 : ℝ))) '' Set.Icc 0 1), ?_, ?_, ?_, ?_⟩
    · rintro q (⟨s, ⟨hs0, hs1⟩, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
      · change a ^ 2 + (s * b) ^ 2 < 4 ∧ (2 - 2 * a ^ 2 + 18 * (s * b) ^ 2 + a ^ 4
          - 6 * a ^ 2 * (s * b) ^ 2 + (s * b) ^ 4) / 4 < 1
        have hc2 : (s * b) ^ 2 ≤ b ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 1 + s))
            (sq_nonneg b)]
        have hc4 : (s * b) ^ 4 ≤ b ^ 4 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hc2) (add_nonneg (sq_nonneg b) (sq_nonneg (s * b)))]
        have hc6 : 6 * (3 - a ^ 2) * (s * b) ^ 2 ≤ 6 * (3 - a ^ 2) * b ^ 2 :=
          mul_le_mul_of_nonneg_left hc2 (by linarith)
        exact ⟨by linarith, by linarith⟩
      · change (s * a) ^ 2 + 0 ^ 2 < 4 ∧ (2 - 2 * (s * a) ^ 2 + 18 * 0 ^ 2 + (s * a) ^ 4
          - 6 * (s * a) ^ 2 * 0 ^ 2 + 0 ^ 4) / 4 < 1
        have hX : (s * a) ^ 2 ≤ a ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 1 + s))
            (sq_nonneg a)]
        have hA : (a ^ 2 - 1) ^ 2 < 3 := by
          nlinarith [mul_nonneg (sub_nonneg.2 ha3) (sq_nonneg b), sq_nonneg (b ^ 2)]
        refine ⟨by nlinarith [sq_nonneg b], ?_⟩
        rcases le_or_gt (a ^ 2) 2 with h2 | h2
        · nlinarith [mul_nonneg (sq_nonneg (s * a)) (sub_nonneg.2 h2),
            mul_nonneg (sq_nonneg (s * a)) (sub_nonneg.2 hX)]
        · nlinarith [mul_nonneg (sq_nonneg (s * a)) (sub_nonneg.2 hX),
            mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h2.le)]
    · exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact IsPreconnected.union (a, 0 * b) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
        (isPreconnected_Icc.image _ (by fun_prop)) (isPreconnected_Icc.image _ (by fun_prop))
  have hnc : ¬ IsPreconnected {p ∈ closure U | crit p} := by
    intro hC
    have hI := hC.image Prod.fst continuous_fst.continuousOn
    have h0 : (0 : ℝ) ∈ Prod.fst '' {p ∈ closure U | crit p} :=
      ⟨(0, 0), ⟨subset_closure h00U, hc00⟩, rfl⟩
    have h1 : (1 : ℝ) ∈ Prod.fst '' {p ∈ closure U | crit p} :=
      ⟨(1, 0), ⟨subset_closure h10U, hc10⟩, rfl⟩
    obtain ⟨⟨a, b⟩, ⟨hpc, hcr⟩, hfa⟩ :=
      hI.Icc_subset h0 h1 (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    obtain ⟨hr, hu⟩ : a ^ 2 + b ^ 2 ≤ 4 ∧
        (2 - 2 * a ^ 2 + 18 * b ^ 2 + a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) / 4 ≤ 1 := hclK hpc
    have ha : a = 1 / 2 := hfa
    obtain ⟨-, h | h⟩ := hcritK a b (hx3 a b hr hu) hcr
    · linarith
    · subst ha
      norm_num at h
  exact ⟨hcd, hUo, hUc, hKcpt, hlap, hfr, hpos, ⟨hc10, h10U, hmin⟩, ⟨hc00, h00U, hne⟩, hnc⟩
