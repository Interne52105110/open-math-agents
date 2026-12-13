import OMAStatements.S_mo_450502
import Mathlib

/-!
Reverse time on the terminal interval. At every contact the reversed g derivative is strictly smaller, so the boundary comparison theorem applies.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450502.main := by
  intro t b₁ b₂ f g _ hb hf hg he s hs
  have aux (u : ℝ → ℝ) (b : ℝ → ℝ → ℝ)
      (hu : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt u (b x (u x)) x)
      (x : ℝ) (hx : x ∈ Set.Icc (-t) 0) :
      HasDerivAt (fun z => u (-z)) (-(b (-x) (u (-x)))) x := by
    simpa [Function.comp_def] using (hu (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      (hasDerivAt_id' x).neg
  have H := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun z => g (-z)) (f' := fun z => -b₂ (-z) (g (-z)))
    (B := fun z => f (-z)) (B' := fun z => -b₁ (-z) (f (-z)))
    (a := -t) (b := 0)
    (fun x hx => (aux g b₂ hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (aux g b₂ hg x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [he])
    (fun x hx => (aux f b₁ hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (aux f b₁ hf x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x _ h => by rw [h]; exact neg_lt_neg (hb _ _))
  simpa using H (x := -s) ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
