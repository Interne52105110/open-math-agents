import OMAStatements.S_mo_233747
import Mathlib

/-!
Factor each component separately. The two unique diagonal fillers form the unique product filler.
-/

open OMA.S_mo_233747 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  intro A _ B _ E M U V h k
  constructor
  · intro X Y f
    obtain ⟨Z, e, m, he, hm, hf⟩ := h.1 f.1
    obtain ⟨W, u, v, hu, hv, hg⟩ := k.1 f.2
    exact ⟨(Z, W), (e, u), (m, v), ⟨he, hu⟩, ⟨hm, hv⟩, Prod.ext hf hg⟩
  · intro X Y Z W e m u v he hm sq
    obtain ⟨a, ha, ua⟩ := h.2 e.1 m.1 u.1 v.1 he.1 hm.1 (congrArg Prod.fst sq)
    obtain ⟨b, hb, ub⟩ := k.2 e.2 m.2 u.2 v.2 he.2 hm.2 (congrArg Prod.snd sq)
    refine ⟨(a, b), ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩, ?_⟩
    intro d hd
    exact Prod.ext (ua d.1 ⟨congrArg Prod.fst hd.1, congrArg Prod.fst hd.2⟩)
      (ub d.2 ⟨congrArg Prod.snd hd.1, congrArg Prod.snd hd.2⟩)
