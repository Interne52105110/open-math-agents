import OMAStatements.S_mo_216101
import Mathlib

/-!
View the pair as a complex number. Each change of modulus is bounded by
the sum of the coordinate changes, hence so is the total variation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_216101.main := by
  intro a b s f g ha hf hg vf vg σ
  have hb := ha.trans_le ((hf 0).1.trans (hf 0).2)
  have he (x : ℝ) : σ x ^ 2 = f x ^ 2 + g x ^ 2 :=
    Real.sq_sqrt (by positivity)
  have bounds (x : ℝ) : Real.sqrt 2 * a ≤ σ x ∧ σ x ≤ Real.sqrt 2 * b := by
    obtain ⟨h₁, h₂⟩ := hf x
    obtain ⟨h₃, h₄⟩ := hg x
    have hp : 0 ≤ σ x := Real.sqrt_nonneg _
    constructor
    · apply le_of_sq_le_sq _ hp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), he]
      nlinarith
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), he]
      nlinarith
  refine ⟨bounds, ?_, ?_⟩
  · let z (x : ℝ) : ℂ := ⟨f x, g x⟩
    have hz (x : ℝ) : σ x = ‖z x‖ := by
      simp [σ, Complex.norm_def, Complex.normSq_apply, z, sq]
    have step (x y : ℝ) :
        edist (σ x) (σ y) ≤ edist (f x) (f y) + edist (g x) (g y) := by
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      apply ENNReal.ofReal_le_ofReal
      rw [hz, hz, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (abs_norm_sub_norm_le (z x) (z y)).trans (Complex.norm_le_abs_re_add_abs_im _)
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr vf,
      lt_top_iff_ne_top.mpr vg⟩)
    apply iSup_le
    rintro ⟨n, u, hu, hs⟩
    refine (Finset.sum_le_sum fun i _ => step (u (i+1)) (u i)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)
  · intro x
    have hp : 0 < σ x := lt_of_lt_of_le (by positivity) (bounds x).1
    rw [div_pow, div_pow, ← add_div, ← he, div_self (pow_ne_zero _ hp.ne')]
