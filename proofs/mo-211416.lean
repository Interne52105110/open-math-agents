import OMAStatements.S_mo_211416
import Mathlib

/-!
Every point lies in a 3-dimensional slice `H` containing `e`, `a` and the point, so it suffices
to show that the support `K` of each such slice is empty. If `K` is not empty, maximize over the
compact set `K` the angular function `⟪β, y⟫ / (-⟪a, y⟫)`, where `β ∈ H` is orthogonal to `e`
and `a`. The maximizer `x0` gives a plane through the axis whose unit normal `u` satisfies
`⟪u, x0⟫ = 0` and `⟪u, y⟫ ≤ 0` on `K`. For the first implication this plane belongs to the
family and `u` is an exterior normal of `K` at `x0`. For the second one, the plane integrals
vanish for normals near `u` and offsets above `-δ/2`, by the data for small offsets and because
the planes miss `K` for large offsets; the support theorem then kills the slice near `x0`.
-/

open OMA.S_mo_211416 in
theorem OMA.solution : type_of% @OMA.S_mo_211416.main := by
  intro n hn e he q _ hq a ha hsep δ hδ
  have hKc : ∀ H : Submodule ℝ (Space n), IsCompact (tsupport (Slice q H)) := fun H =>
    hq.comp_isClosedEmbedding H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have hKa : ∀ (H : Submodule ℝ (Space n)) (y : H), y ∈ tsupport (Slice q H) →
      inner ℝ a (y : Space n) < 0 :=
    fun H y hy => hsep (y : Space n) (tsupport_comp_subset_preimage q continuous_subtype_val hy)
  have key : ∀ (H : Submodule ℝ (Space n)), Module.finrank ℝ H = 3 → ∀ (heH : e ∈ H), a ∈ H →
      (tsupport (Slice q H)).Nonempty → ∃ x0 ∈ tsupport (Slice q H), ∃ u : H, ‖u‖ = 1 ∧
        inner ℝ u ⟨e, heH⟩ = 0 ∧ inner ℝ u x0 = 0 ∧
        ∀ y ∈ tsupport (Slice q H), inner ℝ u y ≤ 0 := by
    intro H h3 heH haH hne
    have hae : inner ℝ (⟨a, haH⟩ : H) ⟨e, heH⟩ = 0 := ha
    have hKa' : ∀ y ∈ tsupport (Slice q H), inner ℝ (⟨a, haH⟩ : H) y < 0 :=
      fun y hy => hKa H y hy
    have hS : Module.finrank ℝ (Submodule.span ℝ (Set.range ![(⟨e, heH⟩ : H), ⟨a, haH⟩])) ≤ 2 := by
      have := finrank_range_le_card (R := ℝ) ![(⟨e, heH⟩ : H), ⟨a, haH⟩]
      rw [Fintype.card_fin] at this
      exact this
    have hSo := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range ![(⟨e, heH⟩ : H), ⟨a, haH⟩]))
    rw [h3] at hSo
    obtain ⟨β, hβ, hβ0⟩ := (Submodule.ne_bot_iff _).mp (fun hbot => by
      rw [hbot, finrank_bot] at hSo
      omega : (Submodule.span ℝ (Set.range ![(⟨e, heH⟩ : H), ⟨a, haH⟩]))ᗮ ≠ ⊥)
    have hβe : inner ℝ (⟨e, heH⟩ : H) β = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
        (⟨0, rfl⟩ : (⟨e, heH⟩ : H) ∈ Set.range ![(⟨e, heH⟩ : H), ⟨a, haH⟩])) hβ
    have hβa : inner ℝ (⟨a, haH⟩ : H) β = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
        (⟨1, rfl⟩ : (⟨a, haH⟩ : H) ∈ Set.range ![(⟨e, heH⟩ : H), ⟨a, haH⟩])) hβ
    obtain ⟨x0, hx0, hmax⟩ := (hKc H).exists_isMaxOn hne
      (f := fun y : H => inner ℝ β y / (-inner ℝ (⟨a, haH⟩ : H) y)) (by
        refine ContinuousOn.div₀ (continuous_const.inner continuous_id).continuousOn
          (continuous_const.inner continuous_id).neg.continuousOn ?_
        intro y hy
        exact (neg_pos.mpr (hKa' y hy)).ne')
    have h1 : ∀ y ∈ tsupport (Slice q H), inner ℝ β y / (-inner ℝ (⟨a, haH⟩ : H) y) ≤
        inner ℝ β x0 / (-inner ℝ (⟨a, haH⟩ : H) x0) := fun y hy => isMaxOn_iff.mp hmax y hy
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = inner ℝ β x0 / (-inner ℝ (⟨a, haH⟩ : H) x0) := ⟨_, rfl⟩
    have hle : ∀ y ∈ tsupport (Slice q H), inner ℝ β y + m * inner ℝ (⟨a, haH⟩ : H) y ≤ 0 := by
      intro y hy
      have hA := neg_pos.mpr (hKa' y hy)
      have h2 := h1 y hy
      rw [← hm, div_le_iff₀ hA] at h2
      linarith [mul_neg m (inner ℝ (⟨a, haH⟩ : H) y)]
    have heq : inner ℝ β x0 + m * inner ℝ (⟨a, haH⟩ : H) x0 = 0 := by
      have hA := neg_pos.mpr (hKa' x0 hx0)
      have h2 : m * (-inner ℝ (⟨a, haH⟩ : H) x0) = inner ℝ β x0 := by
        rw [hm]
        exact div_mul_cancel₀ _ hA.ne'
      linarith [mul_neg m (inner ℝ (⟨a, haH⟩ : H) x0)]
    obtain ⟨u0, hu0⟩ : ∃ u0 : H, u0 = β + m • (⟨a, haH⟩ : H) := ⟨_, rfl⟩
    have hu0y : ∀ y : H, inner ℝ u0 y = inner ℝ β y + m * inner ℝ (⟨a, haH⟩ : H) y := by
      intro y
      rw [hu0]
      show inner ℝ ((β : Space n) + m • a) (y : Space n) =
        inner ℝ (β : Space n) y + m * inner ℝ a (y : Space n)
      rw [inner_add_left, real_inner_smul_left]
    have hu0ne : u0 ≠ 0 := by
      intro h
      have h2 := hu0y β
      rw [h] at h2
      have h0 : inner ℝ (0 : H) β = 0 := inner_zero_left _
      rw [h0, hβa, mul_zero, add_zero] at h2
      exact hβ0 (inner_self_eq_zero.mp h2.symm)
    have hn0 : ‖u0‖ ≠ 0 := norm_ne_zero_iff.mpr hu0ne
    have hsc : ∀ y : H, inner ℝ (‖u0‖⁻¹ • u0) y = ‖u0‖⁻¹ * inner ℝ u0 y := fun y => by
      show inner ℝ (‖u0‖⁻¹ • (u0 : Space n)) (y : Space n) = ‖u0‖⁻¹ * inner ℝ (u0 : Space n) y
      rw [real_inner_smul_left]
    refine ⟨x0, hx0, ‖u0‖⁻¹ • u0, ?_, ?_, ?_, ?_⟩
    · show ‖‖u0‖⁻¹ • (u0 : Space n)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ hn0
    · rw [hsc, hu0y, real_inner_comm (⟨e, heH⟩ : H) β, hβe, hae, mul_zero,
        add_zero, mul_zero]
    · rw [hsc, hu0y, heq, mul_zero]
    · intro y hy
      rw [hsc, hu0y]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle y hy)
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have ext : ∀ m : ℕ, ∀ W : Submodule ℝ (Space n), Module.finrank ℝ W + m = 3 →
      ∃ H : Submodule ℝ (Space n), W ≤ H ∧ Module.finrank ℝ H = 3 := by
    intro m
    induction m with
    | zero =>
      intro W hW
      exact ⟨W, le_rfl, by omega⟩
    | succ m ih =>
      intro W hW
      have hne : W ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, hdim] at hW
        omega
      obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
      obtain ⟨H, hWH, hH⟩ := ih (W ⊔ Submodule.span ℝ {v})
        (by rw [Submodule.finrank_sup_span_singleton hv]; omega)
      exact ⟨H, le_trans le_sup_left hWH, hH⟩
  have cover : ∀ x : Space n, ∃ H : Submodule ℝ (Space n),
      Module.finrank ℝ H = 3 ∧ e ∈ H ∧ a ∈ H ∧ x ∈ H := by
    intro x
    have hW : Module.finrank ℝ (Submodule.span ℝ (Set.range ![e, a, x])) ≤ 3 := by
      have := finrank_range_le_card (R := ℝ) ![e, a, x]
      rw [Fintype.card_fin] at this
      exact this
    obtain ⟨H, hWH, hH⟩ :=
      ext (3 - Module.finrank ℝ (Submodule.span ℝ (Set.range ![e, a, x])))
        (Submodule.span ℝ (Set.range ![e, a, x])) (by omega)
    exact ⟨H, hH, hWH (Submodule.subset_span (⟨0, rfl⟩ : e ∈ Set.range ![e, a, x])),
      hWH (Submodule.subset_span (⟨1, rfl⟩ : a ∈ Set.range ![e, a, x])),
      hWH (Submodule.subset_span (⟨2, rfl⟩ : x ∈ Set.range ![e, a, x]))⟩
  have finish : (∀ H : Submodule ℝ (Space n), Module.finrank ℝ H = 3 → ∀ heH : e ∈ H, a ∈ H →
      tsupport (Slice q H) = ∅) → q = 0 := by
    intro h
    funext x
    obtain ⟨H, h3, heH, haH, hxH⟩ := cover x
    have h0 := h H h3 heH haH
    have h1 : Slice q H ⟨x, hxH⟩ = 0 :=
      image_eq_zero_of_notMem_tsupport (by rw [h0]; simp)
    exact h1
  refine ⟨fun hP => finish fun H h3 heH haH => ?_, fun hR hO => finish fun H h3 heH haH => ?_⟩
  · by_contra hne
    obtain ⟨x0, hx0, u, hu1, hue, hux, huK⟩ :=
      key H h3 heH haH (Set.nonempty_iff_ne_empty.mpr hne)
    have hfam : InFamily (⟨e, heH⟩ : H) δ u 0 := by
      refine ⟨hu1, ?_⟩
      rw [hue]
      simpa using pow_pos hδ 2
    have hNC := hP H h3 heH u 0 hfam x0 hux 1
    rw [one_smul] at hNC
    apply hNC
    refine ⟨hx0, fun h => ?_, innerSL ℝ u, (innerSL ℝ u).contDiff, (innerSL ℝ u).hasFDerivAt, ?_⟩
    · rw [h] at hu1
      simp at hu1
    · refine eventually_nhdsWithin_of_forall fun y hy => ?_
      show inner ℝ u y ≤ inner ℝ u x0
      rw [hux]
      exact huK y hy
  · by_contra hne
    obtain ⟨x0, hx0, u, hu1, hue, hux, huK⟩ :=
      key H h3 heH haH (Set.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨xm, -, hxm⟩ := (hKc H).exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hne)
      continuous_norm.continuousOn
    have hRb : ∀ y ∈ tsupport (Slice q H), ‖y‖ ≤ ‖xm‖ := fun y hy => isMaxOn_iff.mp hxm y hy
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / (2 * (‖xm‖ + 1)) := ⟨_, rfl⟩
    have hpos : 0 < 2 * (‖xm‖ + 1) := by positivity
    have hε : 0 < ε := by
      rw [hεdef]
      positivity
    have hεm : ε * (2 * (‖xm‖ + 1)) = δ := by
      rw [hεdef]
      exact div_mul_cancel₀ _ hpos.ne'
    have hεR : 2 * (ε * ‖xm‖) + 2 * ε = δ := by linear_combination hεm
    have h2ε : 2 * ε ≤ δ := by linarith [mul_nonneg hε.le (norm_nonneg xm)]
    have hrad : ∃ ε > 0, ∀ (v : H) (s : ℝ), ‖v‖ = 1 → ‖v - u‖ < ε → -(δ / 2) < s →
        radon (Slice q H) v s = 0 := by
      refine ⟨ε, hε, fun v s hv hvu hs => ?_⟩
      by_cases hs2 : s < δ / 2
      · apply hR H h3 heH v s
        refine ⟨hv, ?_⟩
        have h1 : inner ℝ v (⟨e, heH⟩ : H) = inner ℝ (v - u) (⟨e, heH⟩ : H) := by
          have hue' : inner ℝ (u : Space n) e = 0 := hue
          show inner ℝ (v : Space n) e = inner ℝ ((v : Space n) - u) e
          rw [inner_sub_left, hue', sub_zero]
        have h2 := abs_real_inner_le_norm (v - u) (⟨e, heH⟩ : H)
        have h3' : ‖(⟨e, heH⟩ : H)‖ = 1 := he
        rw [h3', mul_one, ← h1] at h2
        obtain ⟨h4, h5⟩ := abs_le.mp h2
        generalize inner ℝ v (⟨e, heH⟩ : H) = w at h4 h5 ⊢
        nlinarith [mul_pos (by linarith : (0 : ℝ) < δ / 2 - s) (by linarith : (0 : ℝ) < δ / 2 + s),
          mul_pos (by linarith : (0 : ℝ) < δ / 2 - w) (by linarith : (0 : ℝ) < δ / 2 + w),
          mul_pos hδ hδ]
      · rw [not_lt] at hs2
        have hnot : ∀ w : H, inner ℝ v w = 0 → s • v + w ∉ tsupport (Slice q H) := by
          intro w hw hmem
          have hv' : ‖(v : Space n)‖ = 1 := hv
          have hw' : inner ℝ (v : Space n) (w : Space n) = 0 := hw
          have h7 : inner ℝ (v : Space n) (s • (v : Space n) + w) = s := by
            rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv', hw']
            ring
          have h6 : inner ℝ (v - u) (s • v + w) = s - inner ℝ u (s • v + w) := by
            show inner ℝ ((v : Space n) - u) (s • (v : Space n) + w) =
              s - inner ℝ (u : Space n) (s • (v : Space n) + w)
            rw [inner_sub_left, h7]
          have h4 := real_inner_le_norm (v - u) (s • v + w)
          rw [h6] at h4
          have h5 : ‖v - u‖ * ‖s • v + w‖ ≤ ε * ‖xm‖ :=
            mul_le_mul hvu.le (hRb _ hmem) (norm_nonneg _) hε.le
          linarith [huK _ hmem]
        rw [radon]
        apply MeasureTheory.integral_eq_zero_of_ae
        refine Filter.Eventually.of_forall fun y => ?_
        have hw := ((stdOrthonormalBasis ℝ (Submodule.span ℝ {v})ᗮ).repr.symm y).2
        exact image_eq_zero_of_notMem_tsupport
          (hnot _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw))
    have hzero := hO H h3 heH u (-(δ / 2)) hu1 hrad
    have hnot : x0 ∉ tsupport (Slice q H) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      have hopen : IsOpen {x : H | -(δ / 2) < inner ℝ u x} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have hx0' : x0 ∈ {x : H | -(δ / 2) < inner ℝ u x} := by
        show -(δ / 2) < inner ℝ u x0
        rw [hux]
        linarith
      exact Filter.eventually_of_mem (hopen.mem_nhds hx0') fun x hx => hzero x hx
    exact hnot hx0
