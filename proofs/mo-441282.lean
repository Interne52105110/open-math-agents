import OMAStatements.S_mo_441282
import Mathlib

/-!
Apply dominated differentiation separately to each of the three variations.
The pointwise derivatives agree almost everywhere with the dominating data.
-/

open OMA.S_mo_441282 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_441282.main := by
  intro S E _ μ _ _ ω f u v w hu hv hw
  have step (a b c : S → E) (h : DomDiffParam μ ω f a b c) :
      Integrable (fun s => dirDerivForm ω (f s) (a s) (b s) (c s)) μ ∧
      deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • a s) b c) 0 =
        ∫ s, dirDerivForm ω (f s) (a s) (b s) (c s) ∂μ := by
    obtain ⟨U, D, B, hU, hm, hi, hd, hb, hB, hdiff⟩ := h
    obtain ⟨hI, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t s => ω (f s + t • a s) (b s) (c s)) (F' := D)
      hU hm (by simpa using hi) hd hb hB hdiff
    have e : D 0 =ᵐ[μ] fun s => dirDerivForm ω (f s) (a s) (b s) (c s) :=
      hdiff.mono fun s hs => (hs 0 (mem_of_mem_nhds hU)).deriv.symm
    exact ⟨hI.congr e, hD.deriv.trans (integral_congr_ae e)⟩
  obtain ⟨i₁, e₁⟩ := step u v w hu
  obtain ⟨i₂, e₂⟩ := step v u w hv
  obtain ⟨i₃, e₃⟩ := step w u v hw
  have eq : extDerivDonaldson μ ω f u v w =
      ∫ s, extDerivForm ω (f s) (u s) (v s) (w s) ∂μ := by
    unfold extDerivDonaldson extDerivForm
    rw [e₁, e₂, e₃, ← integral_sub i₁ i₂]
    exact (integral_add (i₁.sub i₂) i₃).symm
  refine ⟨eq, fun h => ?_⟩
  rw [eq]
  simp [h]
