import OMAStatements.S_mo_369806
import Mathlib

/-!
Composing with the second projection gives a proper projection
with compact fiber. The target of the action graph is Hausdorff.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369806.main := by
  intro G X _ _ _ _ _ _
  have h : IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) :=
    isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  exact ⟨h, fun _ hK => h.isCompact_preimage hK⟩
