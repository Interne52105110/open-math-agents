import OMAStatements.S_mo_308744
import Mathlib

/-!
A strictly increasing bijection is an order isomorphism. Its inverse is continuous in the order topology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308744.main := by
  refine ⟨?_, ⟨strictMono_id, continuous_id, Function.bijective_id⟩, ?_, ?_⟩
  · intro f hf hb
    let e := StrictMono.orderIsoOfSurjective f hf hb.2
    exact ⟨e.map_bot, e.map_top⟩
  · intro f g hf hg
    exact ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, hf.2.2.comp hg.2.2⟩
  · intro f hf
    let e := StrictMono.orderIsoOfSurjective f hf.1 hf.2.2.2
    exact ⟨e.symm, ⟨e.symm.strictMono, e.symm.continuous, e.symm.bijective⟩,
      e.symm_apply_apply, e.apply_symm_apply⟩
