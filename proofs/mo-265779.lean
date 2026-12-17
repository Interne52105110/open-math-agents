import OMAStatements.S_mo_265779
import Mathlib

/-!
Take a singleton source and the constant value two in the discrete naturals.
Varying a binary vertex length connects the graft to a single twig.
-/

open OMA.S_mo_265779 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265779.main) := by
  intro h
  let F : Cherry Unit → Unit := fun _ => ()
  have hs : SWStructure F :=
    ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ => continuous_const⟩
  have hp : PrintedStructure F (fun _ => (2 : ℕ)) (fun _ => 2) :=
    ⟨fun _ _ _ _ => continuous_const, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  obtain ⟨G, hG, hm⟩ := h F hs _ continuous_const ⟨_, hp⟩
  let a : Branch Unit := .twig ()
  let p : I → Planted Unit := fun t => (.vertex t a [a], [])
  have ha : BranchChart (fun _ : I => a) := .twig continuous_const
  have hc : Continuous (fun t => G (p t)) :=
    hG.continuous _ _ (.vertex continuous_id ha (.cons ha .nil)) .nil
  have he : G (p 0) = G (p 1) :=
    PreconnectedSpace.constant inferInstance (f := fun t => G (p t)) hc
  have h0 : G (p 0) = G (graft (unary ()) (unary ())) :=
    hG.identify _ _ (.here (.zero a [a]))
  have h1 : G (p 1) = G (unary ()) := hG.cut _ _ (.here (.one a [a]))
  rw [h0, h1, hm, hG.extendsMap] at he
  norm_num at he
