import OMAStatements.S_mo_149874
import Mathlib

/-!
The map `q` from `X` to `Y` (the orbit map followed by the homeomorphism) is continuous, open and
surjective. The preimage of the closed set `F` is closed in `X`, so it is locally compact and
Hausdorff, hence a Baire space. The restriction of `q` to this preimage is a continuous open
surjection onto `F`. Preimages of dense open subsets of `F` are dense and open, their intersection
is dense, and its image under the surjection is dense and contained in the intersection in `F`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149874.main := by
  intro G X Y _ _ _ _ _ _ _ _ _ e F hF
  obtain ⟨q, hq, ho, hs⟩ :
      ∃ q : X → Y, Continuous q ∧ IsOpenMap q ∧ Function.Surjective q :=
    ⟨fun x => e (Quotient.mk (MulAction.orbitRel G X) x), e.continuous.comp continuous_quot_mk,
      e.isOpenMap.comp isOpenMap_quotient_mk'_mul, e.surjective.comp Quot.mk_surjective⟩
  have hlc : LocallyCompactSpace (q ⁻¹' F) := (hF.preimage hq).locallyCompactSpace
  refine ⟨fun f hfo hfd => ?_⟩
  have hd : Dense (⋂ n, (F.restrictPreimage q) ⁻¹' f n) :=
    dense_iInter_of_isOpen_nat (fun n => (hfo n).preimage hq.restrictPreimage)
      (fun n => (hfd n).preimage (ho.restrictPreimage F))
  refine ((Set.restrictPreimage_surjective (t := F) hs).denseRange.dense_image
    hq.restrictPreimage hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_iInter.2 fun n => Set.mem_iInter.1 hx n
