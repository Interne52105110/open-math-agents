import OMAStatements.S_mo_194087
import Mathlib

/-!
Restrict the allowed index sizes by transitivity. For finite intersections any ultrafilter extension works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' h H I F hn hf
    exact H I F hn (fun J hj => hf J (hj.trans_le h))
  · intro δ' δ κ h H I F hn hf
    obtain ⟨U, hu, hc⟩ := H I F hn hf
    exact ⟨U, hu, fun J hj => hc J (hj.trans_le h)⟩
  · intro κ I F hn _
    refine ⟨Ultrafilter.of F, Ultrafilter.of_le F, ?_⟩
    intro J hj S hs
    have : Finite J := Cardinal.mk_lt_aleph0_iff.mp hj
    exact Filter.iInter_mem.mpr hs
