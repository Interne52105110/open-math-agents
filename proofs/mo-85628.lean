import OMAStatements.S_mo_85628
import Mathlib

/-!
A counterexample among posets regarded as categories, where every functor is faithful and every
morphism is an epimorphism. Let `C` be the one-point poset and `D` the two-element chain
`false < true`. The map `L` sending the point to `false` is left adjoint to the constant map `R`,
which is itself left adjoint to the map sending the point to `true`. The counit at `true` is an
epimorphism, but `true` is not isomorphic to `false`, the only object in the image of `L`.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  have gc1 : GaloisConnection (fun _ : Unit => false) (fun _ : Bool => ()) := by
    intro a b
    simp
  have gc2 : GaloisConnection (fun _ : Bool => ()) (fun _ : Unit => true) := by
    intro a b
    simp
  have hF : (gc1.monotone_l.functor).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hR : (gc1.monotone_u.functor).IsLeftAdjoint := ⟨⟨_, ⟨gc2.adjunction⟩⟩⟩
  have hE : Epi (gc1.adjunction.counit.app true) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨e⟩⟩ := h Unit Bool _ _ gc1.adjunction hF hR true hE
  have hle : true ≤ false := leOfHom e.inv
  exact absurd hle (by decide)
