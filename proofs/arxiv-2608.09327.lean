import OMAStatements.S_arxiv_2608_09327
import Mathlib

/-!
The margin is a linear function minus the norm of a linear function, hence concave by the
triangle inequality. The admissible set is the intersection of two strict superlevel sets of
continuous functions, so it is open, and convexity follows from the concavity inequality
together with linearity of the first coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hc : ConcaveOn ℝ Set.univ (OMA.S_arxiv_2608_09327.margin (d := d)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    unfold OMA.S_arxiv_2608_09327.margin
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have h := norm_add_le (a • x.1) (b • y.1)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    linarith
  refine ⟨hc, ?_, ?_⟩
  · have h1 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (0 : Fin (d + 1))).comp continuous_fst)
    have h2 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ |
        0 < OMA.S_arxiv_2608_09327.margin U} := by
      unfold OMA.S_arxiv_2608_09327.margin
      exact isOpen_lt continuous_const (continuous_snd.sub (continuous_norm.comp continuous_fst))
    exact h1.inter h2
  · rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos ha hx1, mul_pos hb hy1]
    · have h := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
      rw [smul_eq_mul, smul_eq_mul] at h
      nlinarith [mul_pos ha hx2, mul_pos hb hy2]
