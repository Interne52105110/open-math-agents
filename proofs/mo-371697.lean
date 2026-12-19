import OMAStatements.S_mo_371697
import Mathlib

/-!
Lift the infinitesimal coordinate and check that the kernel squares to zero.
Apply gluing and unobstructedness, then transport the marking by naturality.
-/

open OMA.S_mo_371697 CategoryTheory DualNumber in
theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  have sur : Function.Surjective (compare f) := by
    intro z
    obtain ⟨a,ha⟩ := hf z.val.2.snd
    refine ⟨(z.val.1,a), Subtype.ext (Prod.ext rfl (TrivSqZeroExt.ext ?_ ha))⟩
    exact z.property
  refine ⟨sur, ?_⟩
  intro F h U V r s q c glue x HA HB restrict ca cb rep inv compat y
  obtain ⟨z,i,rfl⟩ := rep y
  obtain ⟨p,a,b,hb⟩ := glue x z i
  have sq : ∀ u v, compare f u = 0 → compare f v = 0 → u*v = 0 := by
    intro u v hu hv
    have e : u.fst = 0 := congrArg (fun w : joint f => w.val.1) hu
    have g : v.fst = 0 := congrArg (fun w : joint f => w.val.1) hv
    apply TrivSqZeroExt.ext
    · change u.fst * v.fst = 0
      simp [e]
    · change u.fst * v.snd + u.snd * v.fst = 0
      simp [e,g]
  obtain ⟨d,⟨t⟩⟩ := h _ (compare f) sur sq p
  refine ⟨ca d (U.mapIso t ≪≫ a), ?_⟩
  rw [compat]
  apply inv _ _ _ _ (V.mapIso t ≪≫ b)
  rw [Functor.mapIso_trans, Iso.trans_assoc, hb, Functor.mapIso_trans,
    ← Iso.trans_assoc, ← Iso.trans_assoc]
  have nat : s.mapIso (V.mapIso t) ≪≫ c.app p =
      c.app (q.obj d) ≪≫ r.mapIso (U.mapIso t) := by
    apply Iso.ext
    exact c.hom.naturality t.hom
  rw [nat]
