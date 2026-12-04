import OMAStatements.S_mo_240051
import Mathlib

/-!
The set where two homeomorphisms differ lies in `[0,1]`, so its measure is finite; symmetry and
the triangle inequality follow from set identities and subadditivity. If `f ≠ g`, the set where
they differ is open and nonempty, so it contains a nondegenerate interval and has positive measure.
-/

open OMA.S_mo_240051 in
theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  have hsub : ∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} ⊆
        Set.Icc 0 1 := by
    rintro f g _ ⟨x, _, rfl⟩
    exact x.2
  have hfin : ∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      MeasureTheory.volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) ≠ ⊤ := by
    intro f g
    apply ne_top_of_le_ne_top (b := MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    · exact MeasureTheory.measure_mono (hsub f g)
  refine ⟨fun f g => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · intro f g
    constructor
    · intro h0
      by_contra hne
      have hv : MeasureTheory.volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
          {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
        · exact h
        · exact absurd h (hfin f g)
      obtain ⟨x₀, hx₀⟩ : ∃ x, f x ≠ g x := by
        by_contra hc
        apply hne
        apply Homeomorph.ext
        intro x
        exact not_not.mp (not_exists.mp hc x)
      have hU : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} :=
        isOpen_ne_fun f.continuous g.continuous
      obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      have key : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ Set.Icc 0 1 →
          (∀ t ∈ Set.Icc a b, |t - (x₀ : ℝ)| < ε) → False := by
        intro a b hab hI hd
        have hsD : Set.Icc a b ⊆ (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} := by
          intro t ht
          refine ⟨⟨t, hI ht⟩, ?_, rfl⟩
          apply hε
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          exact hd t ht
        have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsD
        rw [hv, Real.volume_Icc] at h1
        have h2 : ENNReal.ofReal (b - a) = 0 := nonpos_iff_eq_zero.mp h1
        rw [ENNReal.ofReal_eq_zero] at h2
        linarith
      obtain ⟨hx0, hx1⟩ := x₀.2
      have hδ1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have hδ2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hδ0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      by_cases hc : (x₀ : ℝ) ≤ 1 / 2
      · apply key (x₀ : ℝ) ((x₀ : ℝ) + min (ε / 2) (1 / 2)) (by linarith)
        · intro t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · intro t ht
          exact abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · rw [not_le] at hc
        apply key ((x₀ : ℝ) - min (ε / 2) (1 / 2)) (x₀ : ℝ) (by linarith)
        · intro t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · intro t ht
          exact abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rintro rfl
      simp [d]
  · intro f g
    have hs : {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} = {x | g x ≠ f x} := by
      ext x
      exact ne_comm
    unfold d
    rw [hs]
  · intro f g h
    unfold d
    rw [← ENNReal.toReal_add (hfin f g) (hfin g h)]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin f g, hfin g h⟩)
    refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_union_le _ _)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hfg : f x = g x
    · right
      exact ⟨x, fun hgh => hx (hfg.trans hgh), rfl⟩
    · left
      exact ⟨x, hfg, rfl⟩
