import OMAStatements.S_mo_31315
import Mathlib

/-!
Take the infimum of each coordinate. Each point gives a lower bound
one unit below its coordinate, so both infima work even without attainment.
Conversely each squared coordinate difference in a box is at most one.
-/

open OMA.S_mo_31315 in
theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S h
    have coord (f : Point → ℝ) (hf : ∀ x ∈ S, ∀ y ∈ S, (f x - f y)^2 ≤ 1)
        (x : Point) (hx : x ∈ S) :
        sInf (f '' S) ≤ f x ∧ f x ≤ sInf (f '' S) + 1 := by
      have hl : f x - 1 ∈ lowerBounds (f '' S) := by
        rintro _ ⟨y, hy, rfl⟩
        nlinarith [hf x hx y hy, sq_nonneg (f x - f y - 1)]
      have hm : f x ∈ f '' S := ⟨x, hx, rfl⟩
      exact ⟨csInf_le ⟨_, hl⟩ hm, sub_le_iff_le_add.mp (le_csInf ⟨_, hm⟩ hl)⟩
    refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), ?_⟩
    intro x hx
    unfold sqDist at h
    obtain ⟨ha, hb⟩ := coord Prod.fst (fun u hu v hv =>
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h u hu v hv)) x hx
    exact ⟨ha, hb, coord Prod.snd (fun u hu v hv =>
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h u hu v hv)) x hx⟩
  · rintro a b x ⟨h₁, h₂, h₃, h₄⟩ y ⟨h₅, h₆, h₇, h₈⟩
    unfold sqDist
    nlinarith [mul_nonneg (show 0 ≤ 1 - (x.1 - y.1) by linarith)
      (show 0 ≤ 1 + (x.1 - y.1) by linarith),
      mul_nonneg (show 0 ≤ 1 - (x.2 - y.2) by linarith)
      (show 0 ≤ 1 + (x.2 - y.2) by linarith)]
