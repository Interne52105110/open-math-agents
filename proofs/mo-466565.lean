import OMAStatements.S_mo_466565
import Mathlib

/-!
Every clause is checked directly. Morphisms are determined by their underlying functions and
laws by their measures, so the categorical clauses hold by unfolding. The clauses about laws
use `δ_a ∗ δ_b = δ_(a+b)`, `μ ∗ δ_0 = μ`, associativity of convolution, the image of a Dirac
measure, and `mean δ_r = r`. For the last clause, additivity at `r = s = 1` would give
`dilate 2 x = x ∗ x` for the law `x = (δ_0 + δ_1)/2`; the left side gives mass `0` to `{1}`
and the right side gives it mass at least `1/4`.
-/

open OMA.S_mo_466565 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_466565.main := by
  have hext : ∀ {A B : OverReal} (f g : Hom A B), f.toFun = g.toFun → f = g := by
    rintro A B ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
    obtain rfl : f = g := h
    rfl
  have lext : ∀ x y : Law, x.μ = y.μ → x = y := by
    rintro ⟨μ, _, _⟩ ⟨ν, _, _⟩ h
    obtain rfl : μ = ν := h
    rfl
  have hdm : ∀ r : ℝ, mean (dirac r) = r := fun r => integral_dirac (fun t : ℝ => t) r
  have hga : ∀ x y : Law, mean (sum x y) = mean x + mean y := fun x y => laws.grade_add x y
  have hdd : ∀ a b : ℝ, sum (dirac a) (dirac b) = dirac (a + b) := fun a b =>
    lext _ _ (Measure.dirac_conv_dirac a b)
  have D1 : ∀ r s : ℝ, dilate r (dirac s) = dirac (r * s) := fun r s =>
    lext _ _ (Measure.map_dirac' (f := fun t : ℝ => r * t) (by fun_prop) s)
  have D2 : ∀ x : Law, dilate 1 x = x := by
    intro x
    apply lext
    show x.μ.map (fun t : ℝ => 1 * t) = x.μ
    rw [show (fun t : ℝ => 1 * t) = id from funext one_mul, Measure.map_id]
  have Z1 : ∀ x : Law, sum (dirac 0) x = x := fun x => lext _ _ (Measure.dirac_zero_conv x.μ)
  have Z2 : ∀ x : Law, sum x (dirac 0) = x := fun x => lext _ _ (Measure.conv_dirac_zero x.μ)
  have C : ∀ (z : Law) (a b : ℝ), a + b = 0 → sum (sum z (dirac a)) (dirac b) = z := by
    intro z a b hab
    apply lext
    show (z.μ.conv (Measure.dirac a)).conv (Measure.dirac b) = z.μ
    rw [Measure.conv_assoc, Measure.dirac_conv_dirac, hab, Measure.conv_dirac_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun A => ⟨toUnit A, trivial, fun f _ => hext _ _ (funext fun x => f.map_grade x)⟩
  · intro A B C' f g
    refine ⟨pair f g, ⟨hext _ _ rfl, hext _ _ rfl⟩, ?_⟩
    rintro h ⟨rfl, rfl⟩
    exact hext _ _ rfl
  · intro A B C' D f g x y
    apply Subtype.ext
    apply Prod.ext
    · show f.toFun (A.scale (B.grade y) x) = C'.scale (D.grade (g.toFun y)) (f.toFun x)
      rw [f.map_scale, g.map_grade]
    · show g.toFun (B.scale (A.grade x) y) = D.scale (C'.grade (f.toFun x)) (g.toFun y)
      rw [g.map_scale, f.map_grade]
  · let u : Hom unit laws :=
      ⟨dirac, hdm, fun x y => (hdd x y).symm, fun r x => (D1 r x).symm⟩
    refine ⟨u, fun r => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hext _ _ (funext fun r => hdm r), hext _ _ rfl, hext _ _ rfl, hext _ _ rfl,
        hext _ _ rfl⟩
    · intro x
      refine ⟨(sum x (dirac (-mean x)), mean x), ⟨?_, ?_⟩, ?_⟩
      · show mean (sum x (dirac (-mean x))) = 0
        rw [hga, hdm, add_neg_cancel]
      · show x = sum (sum x (dirac (-mean x))) (dirac (mean x))
        exact (C x _ _ (neg_add_cancel (mean x))).symm
      · rintro ⟨z, r⟩ ⟨hz, hx⟩
        have hz' : mean z = 0 := hz
        have hx' : x = sum z (dirac r) := hx
        have hr : mean x = r := by rw [hx', hga, hz', hdm, zero_add]
        have hzz : z = sum x (dirac (-mean x)) := by
          rw [hr, hx']
          exact (C z r (-r) (add_neg_cancel r)).symm
        exact Prod.ext hzz hr.symm
    · intro x
      refine ⟨Subtype.ext (Prod.ext ?_ ?_), Subtype.ext (Prod.ext ?_ ?_)⟩
      · show dirac (mean x) = dilate (mean x) (dirac 1)
        rw [D1, mul_one]
      · show x = dilate (mean (dirac 1)) x
        rw [hdm, D2]
      · show x = dilate (mean (dirac 1)) x
        rw [hdm, D2]
      · show dirac (mean x) = dilate (mean x) (dirac 1)
        rw [D1, mul_one]
    · intro x hx
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show x = sum (dilate (mean x) (dirac 1)) (dilate (mean (dirac 1)) x)
        rw [D1, hdm, D2, hx, mul_one, Z1]
      · show x = sum (dilate (mean (dirac 1)) x) (dilate (mean x) (dirac 1))
        rw [D1, hdm, D2, hx, mul_one, Z2]
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · show dirac 1 = dilate (mean (dirac 1)) (dirac 1)
        rw [hdm, D2]
      · show dirac 1 = dilate (mean (dirac 1)) (dirac 1)
        rw [hdm, D2]
    · intro z r hz
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show sum z (dirac r) = sum (sum (dilate (mean z) (dirac 1)) (dilate (mean (dirac 1)) z))
          (dilate r (dilate (mean (dirac 1)) (dirac 1)))
        rw [hdm, D2, D2, D1, D1, hz, mul_one, mul_one, Z1]
      · show sum z (dirac r) = sum (sum (dilate (mean (dirac 1)) z) (dilate (mean z) (dirac 1)))
          (dilate r (dilate (mean (dirac 1)) (dirac 1)))
        rw [hdm, D2, D2, D1, D1, hz, mul_one, mul_one, Z2]
    · exact fun x r => rfl
    · rintro ⟨t, ht, hadd⟩
      obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = (2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) +
          (2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) := ⟨_, rfl⟩
      have ha0 : (2⁻¹ : ENNReal) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
      have hprob : IsProbabilityMeasure ν := by
        constructor
        rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
          measure_univ, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
      have hint : Integrable (fun x : ℝ => x) ν := by
        rw [hν]
        exact ((integrable_dirac (by simp)).smul_measure
          (ENNReal.inv_ne_top.2 two_ne_zero)).add_measure
          ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero))
      have h2 := hadd ⟨ν, hprob, hint⟩ 1 1
      rw [ht, ht, D2] at h2
      have h3 : (ν.map (fun s : ℝ => (1 + 1) * s)) {1} = (ν.conv ν) {1} :=
        congrArg (fun L : Law => L.μ {1}) h2
      have hδ01 : Measure.dirac (0 : ℝ) ({1} : Set ℝ) = 0 := by simp
      have hδ10 : Measure.dirac (1 : ℝ) ({0} : Set ℝ) = 0 := by simp
      have h0 : ν {0} = 2⁻¹ := by
        rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ)), hδ10, smul_zero, add_zero,
          smul_eq_mul, mul_one]
      have h1 : ν {1} = 2⁻¹ := by
        rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)), hδ01, smul_zero, zero_add,
          smul_eq_mul, mul_one]
      have hL : (ν.map (fun s : ℝ => (1 + 1) * s)) {1} = 0 := by
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hν]
        norm_num
      have hR : (2⁻¹ : ENNReal) * 2⁻¹ ≤ (ν.conv ν) {1} :=
        calc (2⁻¹ : ENNReal) * 2⁻¹ = ν {0} * ν {1} := by rw [h0, h1]
          _ = (ν.prod ν) (({0} : Set ℝ) ×ˢ ({1} : Set ℝ)) := (Measure.prod_prod _ _).symm
          _ ≤ (ν.prod ν) ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' {1}) := measure_mono (by
              rintro ⟨p, q⟩ ⟨hp, hq⟩
              have hp' : p = 0 := hp
              have hq' : q = 1 := hq
              show p + q = 1
              rw [hp', hq', zero_add])
          _ = (ν.conv ν) {1} :=
            (Measure.map_apply (by fun_prop) (measurableSet_singleton 1)).symm
      rw [← h3, hL] at hR
      exact mul_ne_zero ha0 ha0 (nonpos_iff_eq_zero.1 hR)
