import OMAStatements.S_mo_136724
import Mathlib

/-!
For genus two take a 24-gon and twelve triangles. Giving each triangle
a sufficiently small positive area beats the proposed dodecagon.
Compare the two inverse hyperbolic cosines by doubling the smaller one.
-/

open Real OMA.S_mo_136724 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136724.main) := by
  intro H
  have hp := Real.pi_pos
  have h8 : 0.923 < cos (π / 8) := by
    rw [cos_pi_div_eight]
    have h2 : (1.41 : ℝ) < √2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) + √2),
      Real.sqrt_nonneg (2 + √2)]
  have h4 : 0 < cos (π / 4) ∧ cos (π / 4) < 0.708 := by
    rw [cos_pi_div_four]
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h12 : 0.964 < cos (π / 12) := by
    have hu : π / 12 < 0.264 := by linarith [Real.pi_lt_d2]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := π / 12)]
  let b := cos (π / 12) / cos (π / 4)
  have hb : 1.36 < b := (lt_div_iff₀ h4.1).2 (by linarith [h4.2])
  let a := (1.084 : ℝ)
  have ha : 1 ≤ a := by norm_num [a]
  have gap : 2 * arcosh a < arcosh b := by
    by_contra! h
    have hc : cosh (arcosh b) ≤ cosh (2 * arcosh a) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (arcosh_nonneg (by linarith : 1 ≤ b))]
        exact h.trans (le_abs_self _))
    rw [cosh_arcosh (by linarith : 1 ≤ b), cosh_two_mul] at hc
    have hs := Real.cosh_sq_sub_sinh_sq (arcosh a)
    rw [cosh_arcosh ha] at hc hs
    unfold a at hc
    unfold a at hs
    linarith
  let P := regularHyperbolicPolygonPerimeter
  have hcont : ContinuousAt (P 3) 0 := by
    unfold P regularHyperbolicPolygonPerimeter Real.arcosh
    apply ContinuousAt.const_mul
    apply ContinuousAt.log
    · norm_num only [Nat.cast_ofNat]
      fun_prop (disch := norm_num [cos_pi_div_three])
    · norm_num [cos_pi_div_three]
  have hzero : P 3 0 = 0 := by
    norm_num [P, regularHyperbolicPolygonPerimeter, cos_pi_div_three, arcosh_zero]
  have small : ∀ᶠ t : ℝ in 𝓝 0, P 3 t < 2 * arcosh b - 4 * arcosh a :=
    hcont.eventually (gt_mem_nhds (by rw [hzero]; linarith))
  obtain ⟨t, ht, hsmall, ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((small.and (gt_mem_nhds (by positivity : (0 : ℝ) < π / 4))).filter_mono
      nhdsWithin_le_nhds)).exists
  change 0 < t at ht
  change t < π / 4 at ht'
  let u := 4 * π - 12 * t
  have hu : 0 < u := by unfold u; linarith
  have h24 : P 24 u ≤ 48 * arcosh a := by
    unfold P regularHyperbolicPolygonPerimeter
    norm_num
    have hden : 0.923 < cos (π / 24 + u / 48) := h8.trans_le
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by unfold u; linarith))
    have hnum : 0 < cos (π / 24) := by
      exact lt_of_lt_of_le (by linarith : 0 < cos (π / 8))
        (le_trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
          (by linarith : π / 24 ≤ π / 8)) le_rfl) 
    apply (arcosh_le_arcosh (div_pos hnum (by linarith : 0 < cos (π / 24 + u / 48))) (by norm_num : (0 : ℝ) < 271 / 250)).2
    apply (div_le_iff₀ (by linarith : 0 < cos (π / 24 + u / 48))).2
    linarith [cos_le_one (π / 24)]
  let μ : Fin 13 → ℕ := fun j => if j = 0 then 24 else 3
  let α : Fin 13 → ℝ := fun j => if j = 0 then u else t
  have hd : AdmissibleSideData 2 μ := by
    refine ⟨by decide, ?_, ?_⟩
    · intro j
      cases j using Fin.cases <;> norm_num [μ]
    · rw [Fin.sum_univ_succ]
      norm_num [μ]
  have hv : AdmissibleAreaVector μ (hyperbolicClosedSurfaceArea 2) α := by
    constructor
    · intro j
      cases j using Fin.cases <;> norm_num [μ, α] <;> unfold u at * <;> constructor <;> linarith
    · rw [Fin.sum_univ_succ]
      norm_num [α, u, hyperbolicClosedSurfaceArea]
      ring
  have eq := H 2 μ hd ⟨α, hv⟩
  have he : perimeterInfimum μ (hyperbolicClosedSurfaceArea 2) = 24 * arcosh b := by
    rw [eq]
    unfold rightAngledRegularHyperbolicPolygonPerimeter regularHyperbolicPolygonPerimeter
      hyperbolicClosedSurfaceArea b
    change 2 * (↑(12 : ℕ) : ℝ) * arcosh (cos (π / ↑(12 : ℕ)) /
      cos (π / ↑(12 : ℕ) + 2 * π * (2 * ↑(2 : ℕ) - 2) / (2 * ↑(12 : ℕ)))) = _
    push_cast
    ring_nf
  have pos : 0 < 24 * arcosh b := by
    exact mul_pos (by norm_num) (arcosh_pos (by linarith))
  let S := {p : ℝ | ∃ β : Fin 13 → ℝ,
    AdmissibleAreaVector μ (hyperbolicClosedSurfaceArea 2) β ∧ p = polygonPerimeterSum μ β}
  change sInf S = _ at he
  have bd : BddBelow S := by
    by_contra hn
    rw [Real.sInf_of_not_bddBelow hn] at he
    linarith
  have hl := csInf_le bd (show polygonPerimeterSum μ α ∈ S from ⟨α, hv, rfl⟩)
  rw [he] at hl
  have hs : polygonPerimeterSum μ α = P 24 u + 12 * P 3 t := by
    unfold polygonPerimeterSum
    rw [Fin.sum_univ_succ]
    simp [μ, α, P]
  rw [hs] at hl
  linarith
