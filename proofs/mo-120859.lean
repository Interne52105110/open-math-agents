import OMAStatements.S_mo_120859
import Mathlib

/-!
Evaluation splits by constant loops. Divide out the initial value on the left to get the unique based loop.
-/

theorem OMA.solution : type_of% @OMA.S_mo_120859.main := by
  intro G _ _ _
  refine ⟨?_,  ?_, fun g => ⟨ContinuousMap.const Circle g, rfl⟩, ?_⟩
  · exact { continuous_mul := continuous_mul
            continuous_inv := by
              refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
              exact (show Continuous (fun x : C(Circle, G) × Circle => x.1 x.2)
                from continuous_eval).inv }
  · change Continuous (fun γ : C(Circle, G) => γ 1)
    fun_prop
  · intro γ
    refine ⟨(γ 1, ⟨(ContinuousMap.const Circle (γ 1))⁻¹ * γ, by simp⟩), by simp, ?_⟩
    rintro ⟨g, ω, hω⟩ h
    change γ = ContinuousMap.const Circle g * ω at h
    have e : γ 1 = g := by rw [h]; simp [hω]
    apply Prod.ext e.symm
    apply Subtype.ext
    change ω = (ContinuousMap.const Circle (γ 1))⁻¹ * γ
    rw [e, h, inv_mul_cancel_left]
