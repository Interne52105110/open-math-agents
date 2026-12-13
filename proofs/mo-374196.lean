import OMAStatements.S_mo_374196
import Mathlib

/-!
Endpoint incidence is the projection of a closed equality locus along a compact interval. Take complements and use the path operations.
-/

open OMA.S_mo_374196 in
theorem OMA.solution : type_of% @OMA.S_mo_374196.main := by
  constructor
  · have aux (f g : PlanarCurve × PlanarCurve → PlanarCurve)
        (hf : Continuous f) (hg : Continuous g) (t : unitInterval) :
        IsOpen {p | f p t ∉ Set.range (g p)} := by
      let S := {q : (PlanarCurve × PlanarCurve) × unitInterval | g q.1 q.2 = f q.1 t}
      have hc : IsClosed S := isClosed_eq
        ((hg.comp continuous_fst).eval continuous_snd)
        ((hf.comp continuous_fst).eval continuous_const)
      have he : {p | f p t ∉ Set.range (g p)} = (Prod.fst '' S)ᶜ := by
        ext p
        simp [S, Set.mem_range]
      rw [he]
      exact (isClosedMap_fst_of_compactSpace S hc).isOpen_compl
    exact (aux _ _ continuous_fst continuous_snd 0).inter
      ((aux _ _ continuous_fst continuous_snd 1).inter
        ((aux _ _ continuous_snd continuous_fst 0).inter
          (aux _ _ continuous_snd continuous_fst 1)))
  · exact ⟨fun p => JoinedIn.refl p.property, fun h => JoinedIn.symm h,
      fun h k => JoinedIn.trans h k⟩
