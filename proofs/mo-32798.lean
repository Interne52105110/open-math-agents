import OMAStatements.S_mo_32798
import Mathlib

/-!
The composite of the homotheties of centers x, y and ratios ε, μ is the homothety of ratio εμ
and center z = c • (y -ᵥ x) +ᵥ x, where c (1 - εμ) = ε (1 - μ); this is possible since εμ < 1.
Everything is written relative to x and reduces to a vector identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_32798.main := by
  intro V P _ _ _ x y ε μ hε hμ
  have hd : 0 < 1 - ε * μ := by nlinarith [hε.1, hε.2, hμ.1, hμ.2]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 - ε * μ) = ε * (1 - μ) :=
    ⟨_, div_mul_cancel₀ _ hd.ne'⟩
  refine ⟨c • (y -ᵥ x) +ᵥ x, ?_⟩
  ext p
  simp only [AffineMap.comp_apply, AffineMap.homothety_apply]
  rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, vadd_vadd, ← vsub_sub_vsub_cancel_right p y x]
  congr 1
  linear_combination (norm := module) hc.symm • (y -ᵥ x)
