import OMAStatements.S_mo_456040
import Mathlib

/-!
A composable string of arrows in a thin category is the same as a monotone map from
`Fin (n + 1)`, naturally in `n`, which gives the isomorphism of simplicial sets. Any morphism of
simplicial sets induces a continuous map of realizations (it respects the gluing by naturality),
so the isomorphism gives a homeomorphism. The last part is Mathlib's description of the
nondegenerate simplices of the nerve of a partial order.
-/

open CategoryTheory OMA.S_mo_456040 in
theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  refine ⟨fun P _ => ?_, fun P _ n c => PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c⟩
  let E : ∀ n : ℕ, ComposableArrows P n ≃ (Fin (n + 1) →o P) := fun n =>
    { toFun := fun c => ⟨c.obj, c.monotone⟩
      invFun := fun f => f.monotone.functor
      left_inv := fun c => CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  let iso : nerve P ≅ chains P :=
    NatIso.ofComponents (fun Δ => (E Δ.unop.len).toIso) (fun _ => by ext; rfl)
  refine ⟨⟨iso⟩, ?_⟩
  have hmap : ∀ (S T : type_of% (nerve P)) (φ : S ⟶ T), ∃ F : Realization S → Realization T,
      Continuous F ∧ ∀ n c a, F (chart S n c a) = chart T n (φ.app _ c) a := by
    intro S T φ
    refine ⟨Quot.lift (fun p => chart T p.1 (φ.app _ p.2.1) p.2.2) ?_, ?_, fun _ _ _ => rfl⟩
    · rintro _ _ ⟨n, m, f, c, a⟩
      show chart T n (φ.app _ (S.map f.op c)) a = chart T m (φ.app _ c) (pushWeights f.toOrderHom a)
      rw [NatTrans.naturality_apply]
      exact Quot.sound (Gluing.reindex n m f (φ.app _ c) a)
    · refine continuous_iSup_dom.mpr fun n => continuous_iSup_dom.mpr fun c => ?_
      refine continuous_coinduced_dom.mpr ?_
      change Continuous (chart T n (φ.app _ c))
      exact continuous_iff_coinduced_le.mpr (le_iSup₂_of_le n (φ.app _ c) le_rfl)
  obtain ⟨F, hF, hF'⟩ := hmap _ _ iso.hom
  obtain ⟨G, hG, hG'⟩ := hmap _ _ iso.inv
  refine ⟨⟨⟨F, G, ?_, ?_⟩, hF, hG⟩⟩
  · refine Quot.ind fun p => ?_
    obtain ⟨n, c, a⟩ := p
    change G (F (chart _ n c a)) = chart _ n c a
    rw [hF', hG']
    simp
  · refine Quot.ind fun p => ?_
    obtain ⟨n, c, a⟩ := p
    change F (G (chart _ n c a)) = chart _ n c a
    rw [hG', hF']
    simp
