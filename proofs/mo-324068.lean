import OMAStatements.S_mo_324068
import Mathlib

/-!
An isometry `g` sends the configuration `p` to a configuration with the same mutual distances,
so it fixes every `p i`; then every point `x` has the same distances to the `p i` as `g x`, so
`g x = x`. Hence the isometry group is trivial, every subgroup is a one-point space, and a
one-point space is connected for any topology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p hrig hsep H _
  have hg : ∀ g : X ≃ᵢ X, g = 1 := by
    intro g
    have hq : (fun i => g (p i)) = p := hrig _ fun i j => g.dist_eq (p i) (p j)
    ext x
    show g x = x
    refine hsep _ _ fun i => ?_
    have hi : g (p i) = p i := congrFun hq i
    calc dist (g x) (p i) = dist (g x) (g (p i)) := by rw [hi]
      _ = dist x (p i) := g.dist_eq x (p i)
  have hs : Subsingleton H := ⟨fun a b => Subtype.ext ((hg a).trans (hg b).symm)⟩
  have hpre : PreconnectedSpace H :=
    ⟨Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton⟩
  exact @ConnectedSpace.mk _ _ hpre ⟨1⟩
