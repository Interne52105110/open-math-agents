import OMAStatements.S_mo_208235
import Mathlib

/-!
Regard the family as a homotopy between identity maps. Naturality along a representative loop gives commutation, hence triviality when the center is trivial.
-/

open OMA.S_mo_208235 in
theorem OMA.solution : type_of% @OMA.S_mo_208235.main := by
  constructor
  · intro X _ x H h0 h1
    let F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X) :=
      ⟨H, h0, h1⟩
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g at hp
    subst g
    exact (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt F p)).symm
  · intro X _ x hz H h0 h1
    apply Subgroup.mem_bot.mp
    rw [← hz, Subgroup.mem_center_iff]
    let F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X) :=
      ⟨H, h0, h1⟩
    intro g
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g at hp
    subst g
    exact (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt F p)).symm
