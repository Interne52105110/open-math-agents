import OMAStatements.S_mo_335946
import Mathlib

/-!
Transport the charts along the isomorphism `e`: a point `z` of `H` lies in the new chart iff
`e.inv z` lies in the old one. Naturality of `e.inv` gives the restriction property and the open
cover property (with the same opens), and `e` restricts to isomorphisms of the chart functors.
-/

open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  have natInv : ∀ {S T : Scheme} (f : T ⟶ S) (z : H.obj (op S)),
      e.inv.app (op T) (H.map f.op z) = G.map f.op (e.inv.app (op S) z) :=
    fun f z => NatTrans.naturality_apply e.inv f.op z
  let B : {I : Finset (Fin (n+1)) // I.card = n-k} → OMA.S_mo_335946.Chart H := fun i =>
    { mem := fun S z => (A i).mem S (e.inv.app (op S) z)
      restrict := fun {S T} f {x} hx => by
        rw [natInv]
        exact (A i).restrict f hx }
  refine ⟨B, ?_, fun i S z => Iff.rfl, fun i => ?_⟩
  · intro S x
    obtain ⟨U, hU, hmem⟩ := hA S (e.inv.app (op S) x)
    refine ⟨U, hU, fun i T f => ?_⟩
    show (A i).mem T (e.inv.app (op T) (H.map f.op x)) ↔ _
    rw [natInv]
    exact hmem i T f
  · refine ⟨NatIso.ofComponents (fun S => Equiv.toIso
      { toFun := fun x => ⟨e.hom.app S x.val, by
          show (A i).mem S.unop (e.inv.app S (e.hom.app S x.val))
          rw [Iso.hom_inv_id_app_apply]
          exact x.property⟩
        invFun := fun y => ⟨e.inv.app S y.val, y.property⟩
        left_inv := fun x => Subtype.ext (Iso.hom_inv_id_app_apply e S x.val)
        right_inv := fun y => Subtype.ext (Iso.inv_hom_id_app_apply e S y.val) }) ?_,
      fun S x => rfl⟩
    intro S T f
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply e.hom f x.val
