import OMAStatements.S_mo_390226
import Mathlib

/-!
Only sampling and the limits are used. For a cutoff s the limit CDF F vanishes on x ≤ 0 and equals 1
on x ≥ s, so its derivative vanishes there (one-sided uniqueness of derivatives). For 0 < s' < s and
x ≤ s' the empirical ratios multiply: F_s x = F_{s'} x * F_s s', so on (0,1) the derivative of F_1 at x
is F_x'(x) * F_1 x = 0. Thus F_1 has zero derivative everywhere, yet F_1 0 = 0 and F_1 1 = 1.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_390226.main := by
  rintro ⟨A, -, -, hS, h⟩
  have hi : ∀ s > 0, ∀ F : ℝ → ℝ,
      (∀ x, Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 (F x))) →
      ∀ x ≤ 0, F x = 0 := by
    intro s _ F hF x hx
    have he : ∀ t, OMA.S_mo_390226.empirical A s t x = 0 := by
      intro t
      have hp : OMA.S_mo_390226.pairs A (min x s) t = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro p ⟨-, -, h1, -, h2⟩
        have : min x s ≤ 0 := (min_le_left x s).trans hx
        linarith
      simp only [OMA.S_mo_390226.empirical, OMA.S_mo_390226.count, hp, Set.ncard_empty,
        Nat.cast_zero, zero_div]
    have h1 : Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 0) := by
      simp only [he]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hF x) h1
  have hii : ∀ s > 0, ∀ F : ℝ → ℝ,
      (∀ x, Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 (F x))) →
      ∀ x ≥ s, F x = 1 := by
    intro s hs F hF x hx
    have h1 : Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hS s hs] with t ht
      have hpos : (0:ℝ) < OMA.S_mo_390226.count A s t := by
        unfold OMA.S_mo_390226.count
        exact_mod_cast (Set.ncard_pos ht.1).mpr ht.2
      simp only [OMA.S_mo_390226.empirical, min_eq_right hx]
      exact (div_self hpos.ne').symm
    exact tendsto_nhds_unique (hF x) h1
  have hiii : ∀ s s' : ℝ, 0 < s' → s' < s → ∀ F F' : ℝ → ℝ,
      (∀ x, Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 (F x))) →
      (∀ x, Tendsto (fun t => OMA.S_mo_390226.empirical A s' t x) atTop (𝓝 (F' x))) →
      ∀ x ≤ s', F x = F' x * F s' := by
    intro s s' hs' hss F F' hF hF' x hx
    have h1 : Tendsto (fun t => OMA.S_mo_390226.empirical A s' t x *
        OMA.S_mo_390226.empirical A s t s') atTop (𝓝 (F' x * F s')) := (hF' x).mul (hF s')
    refine tendsto_nhds_unique (hF x) (h1.congr' ?_)
    filter_upwards [hS s' hs'] with t ht
    have hpos : OMA.S_mo_390226.count A s' t ≠ 0 := by
      unfold OMA.S_mo_390226.count
      exact_mod_cast ((Set.ncard_pos ht.1).mpr ht.2).ne'
    simp only [OMA.S_mo_390226.empirical, min_eq_left hx, min_eq_left (hx.trans hss.le),
      min_eq_left hss.le]
    exact div_mul_div_cancel₀ hpos
  have hiv : ∀ s > 0, ∀ F d : ℝ → ℝ,
      (∀ x, Tendsto (fun t => OMA.S_mo_390226.empirical A s t x) atTop (𝓝 (F x))) →
      (∀ x, HasDerivAt F (d x) x) → (∀ x ≥ s, d x = 0) ∧ (∀ x ≤ 0, d x = 0) := by
    intro s hs F d hF hd
    constructor
    · intro x hx
      have h2 : HasDerivWithinAt F 0 (Set.Ici x) x :=
        (hasDerivWithinAt_const (x := x) (s := Set.Ici x) (c := (1:ℝ))).congr
          (fun y hy => hii s hs F hF y (le_trans hx hy)) (hii s hs F hF x hx)
      exact (uniqueDiffWithinAt_Ici x).eq_deriv _ (hd x).hasDerivWithinAt h2
    · intro x hx
      have h2 : HasDerivWithinAt F 0 (Set.Iic x) x :=
        (hasDerivWithinAt_const (x := x) (s := Set.Iic x) (c := (0:ℝ))).congr
          (fun y hy => hi s hs F hF y (le_trans hy hx)) (hi s hs F hF x hx)
      exact (uniqueDiffWithinAt_Iic x).eq_deriv _ (hd x).hasDerivWithinAt h2
  obtain ⟨d, ⟨-, -, F, hF, hd⟩, -⟩ := h 1 one_pos
  have hzero : ∀ x, d x = 0 := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · exact (hiv 1 one_pos F d hF hd).2 x hx
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (hiv 1 one_pos F d hF hd).1 x hx1
    obtain ⟨d', ⟨-, -, F', hF', hd'⟩, -⟩ := h x hx
    have hd'x : d' x = 0 := (hiv x hx F' d' hF' hd').1 x le_rfl
    have h2 : HasDerivWithinAt F (d' x * F x) (Set.Iic x) x :=
      ((hd' x).hasDerivWithinAt.mul_const (F x)).congr
        (fun y hy => hiii 1 x hx hx1 F F' hF hF' y hy) (hiii 1 x hx hx1 F F' hF hF' x le_rfl)
    rw [hd'x, zero_mul] at h2
    exact (uniqueDiffWithinAt_Iic x).eq_deriv _ (hd x).hasDerivWithinAt h2
  have hdiff : Differentiable ℝ F := fun x => (hd x).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun x => (hd x).deriv.trans (hzero x)) 0 1
  rw [hi 1 one_pos F hF 0 le_rfl, hii 1 one_pos F hF 1 le_rfl] at hc
  exact zero_ne_one hc
