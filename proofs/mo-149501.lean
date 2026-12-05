import OMAStatements.S_mo_149501
import Mathlib

/-!
Every point (0, 1/2, y) is focal: it is cyl (0, y, 1/2), and there the first coordinate of cyl,
x (1 - 2 z), has zero derivative (both factors vanish at the point), so the differential of cyl
misses (1, 0, 0). Hence the focal points on that line are not isolated.
-/

open OMA.S_mo_149501 in
theorem OMA.solution : type_of% @OMA.S_mo_149501.main := by
  have hfocal : ∀ y : ℝ, focal (0, 1/2, y) := by
    intro y
    left
    refine ⟨(0, y, 1/2), ?_, ?_⟩
    · simp only [cyl]
      norm_num
    · intro hsurj
      have hd : DifferentiableAt ℝ cyl ((0 : ℝ), y, (1/2 : ℝ)) := by
        unfold cyl
        fun_prop
      have hfun : (fun q : E => (cyl q).1) = fun q : E => q.1 * (1 - 2 * q.2.2) := by
        funext q
        simp only [cyl]
        ring
      have hcomp := hd.hasFDerivAt.fst
      rw [hfun] at hcomp
      have h1 : HasFDerivAt (fun q : E => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
          ((0 : ℝ), y, (1/2 : ℝ)) := hasFDerivAt_fst
      have h2 : DifferentiableAt ℝ (fun q : E => 1 - 2 * q.2.2) ((0 : ℝ), y, (1/2 : ℝ)) := by
        fun_prop
      have heq := hcomp.unique (h1.mul h2.hasFDerivAt)
      obtain ⟨v, hv⟩ := hsurj (1, 0, 0)
      have := congrArg (fun L => L v) heq
      norm_num [hv] at this
  intro H
  obtain ⟨ε, hε, hH⟩ := H 0 (hfocal 0)
  have := hH (ε / 2) (hfocal _) (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
  linarith
