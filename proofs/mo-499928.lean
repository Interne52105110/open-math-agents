import OMAStatements.S_mo_499928
import Mathlib

/-!
All quotients are bounded below by zero. Inclusion reverses infima,
and evaluating the eigenvector identity at the vector gives its quotient.
-/

open OMA.S_mo_499928 in
theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  have lower (S : Submodule ℝ V) (u : V) (hu : u ∈ S) (hne : u ≠ 0) :
      rayleighInf a b S ≤ a u u / b u u := by
    unfold rayleighInf
    refine csInf_le ?_ ?_
    · exact ⟨0, by
        rintro _ ⟨v, _, hv, rfl⟩
        exact div_nonneg (ha v) (hb v hv).le⟩
    exact ⟨u, hu, hne, rfl⟩
  have anti (S T : Submodule ℝ V) (h : S ≤ T) (hex : ∃ v ∈ S, v ≠ 0) :
      rayleighInf a b T ≤ rayleighInf a b S := by
    obtain ⟨v, hv, hn⟩ := hex
    unfold rayleighInf
    refine le_csInf ?_ ?_
    · exact ⟨a v v / b v v, v, hv, hn, rfl⟩
    rintro _ ⟨u, hu, hne, rfl⟩
    exact lower T u (h hu) hne
  refine ⟨fun S => anti S ⊤ le_top, anti, ?_⟩
  intro S u μ hu hn h
  exact (lower S u hu hn).trans_eq ((div_eq_iff (hb u hn).ne').mpr (h u hu))
