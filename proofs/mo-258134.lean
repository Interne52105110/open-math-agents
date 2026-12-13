import OMAStatements.S_mo_258134
import Mathlib

/-!
Completing the square identifies energy minimization with nearest
point projection. The two variational inequalities force uniqueness.
-/

open OMA.S_mo_258134 in
theorem OMA.solution : type_of% @OMA.S_mo_258134.main := by
  intro H _ _ K hK f
  constructor
  · intro u hu
    have hc (v : H) : energy f u ≤ energy f v ↔ ‖f - u‖ ≤ ‖f - v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
        norm_sub_sq_real]
      unfold energy
      constructor <;> intro h <;> linarith
    let _ : Nonempty K := ⟨⟨u,hu⟩⟩
    have hbd : BddBelow (Set.range fun w : K => ‖f - (w : H)‖) :=
      ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩
    have hn := norm_eq_iInf_iff_real_inner_le_zero (u := f) hK hu
    simp only [inner_sub_left, sub_nonpos] at hn
    rw [← hn]
    constructor
    · intro h v hv
      apply (hc v).2
      rw [h]
      exact ciInf_le hbd (⟨v,hv⟩ : K)
    · intro h
      exact le_antisymm (le_ciInf fun v => (hc v).1 (h v v.property))
        (ciInf_le hbd (⟨u,hu⟩ : K))
  · intro u hu v hv h g
    have a := h v hv
    have b := g u hu
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    rw [← neg_sub u v, inner_neg_right, inner_neg_right] at a
    apply le_antisymm _ real_inner_self_nonneg
    rw [inner_sub_left]
    linarith
