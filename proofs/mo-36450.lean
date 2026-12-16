import OMAStatements.S_mo_36450
import Mathlib

/-!
Descend the twist on tensors to coinvariants. The inverse is adjoint to
tensoring the unit of induction. Cancel the comparison maps in the trace,
and reindex the sum by the action on left cosets.
-/

set_option maxHeartbeats 1600000 in
open CategoryTheory CategoryTheory.MonoidalCategory Representation in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  classical
  have proj {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
      (U : Rep k H) (W : Rep k G) :
      ∃ e : (MonoidalCategory.tensorObj U (Rep.ind φ W)) ≅ Rep.ind φ (Rep.res φ U ⊗ W),
        ∀ (u : U) (h : H) (w : W),
          e.hom.hom (u ⊗ₜ[k] IndV.mk φ W.ρ h w) =
            IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w) := by
    let V := Rep.res φ U ⊗ W
    have rel (g : G) (h : H) (x : V) :
        IndV.mk φ V.ρ (φ g * h) (V.ρ g x) = IndV.mk φ V.ρ h x := by
      simpa [IndV.mk, ofMulAction_single] using
        Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) V.ρ) g
          (MonoidAlgebra.single h 1 ⊗ₜ[k] x)
    let L (u : U) : IndV φ W.ρ →ₗ[k] IndV φ V.ρ :=
      Coinvariants.lift _ (TensorProduct.lift <|
        (Finsupp.lift _ _ _ fun h => IndV.mk φ V.ρ h ∘ₗ TensorProduct.mk k U W (U.ρ h u)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
            ext h w
            simpa [V, ofMulAction_single] using rel g h (U.ρ h u ⊗ₜ[k] w)
    have hl (u : U) (h : H) (w : W) :
        L u (IndV.mk φ W.ρ h w) = IndV.mk φ V.ρ h (U.ρ h u ⊗ₜ[k] w) := by
      simp [L]
      rfl
    let F : U →ₗ[k] IndV φ W.ρ →ₗ[k] IndV φ V.ρ :=
      { toFun := L
        map_add' := by
          intro u v
          apply IndV.hom_ext
          intro h
          apply LinearMap.ext
          intro w
          change L (u + v) (IndV.mk φ W.ρ h w) =
            L u (IndV.mk φ W.ρ h w) + L v (IndV.mk φ W.ρ h w)
          rw [hl, hl, hl, map_add, TensorProduct.add_tmul, map_add]
        map_smul' := by
          intro a u
          apply IndV.hom_ext
          intro h
          apply LinearMap.ext
          intro w
          change L (a • u) (IndV.mk φ W.ρ h w) = a • L u (IndV.mk φ W.ρ h w)
          rw [hl, hl, map_smul, ← TensorProduct.smul_tmul', map_smul] }
    let f : MonoidalCategory.tensorObj U (Rep.ind φ W) ⟶ Rep.ind φ V :=
      Rep.ofHom ⟨TensorProduct.lift F, fun g => by
        apply TensorProduct.ext
        apply LinearMap.ext
        intro u
        apply IndV.hom_ext
        intro h
        apply LinearMap.ext
        intro w
        change L (U.ρ g u) (ind φ W.ρ g (IndV.mk φ W.ρ h w)) =
          ind φ V.ρ g (L u (IndV.mk φ W.ρ h w))
        rw [ind_mk, hl, hl, ind_mk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]⟩
    have hf (u : U) (h : H) (w : W) :
        f.hom (u ⊗ₜ[k] IndV.mk φ W.ρ h w) = IndV.mk φ V.ρ h (U.ρ h u ⊗ₜ[k] w) :=
      hl u h w
    let j : W ⟶ Rep.res φ (Rep.ind φ W) := (Rep.indResHomEquiv φ W (Rep.ind φ W)) (𝟙 _)
    let jU : V ⟶ Rep.res φ (MonoidalCategory.tensorObj U (Rep.ind φ W)) := Rep.res φ U ◁ j
    let b : Rep.ind φ V ⟶ MonoidalCategory.tensorObj U (Rep.ind φ W) :=
      (Rep.indResHomEquiv φ V (MonoidalCategory.tensorObj U (Rep.ind φ W))).symm jU
    have hb (u : U) (h : H) (w : W) :
        b.hom (IndV.mk φ V.ρ h (u ⊗ₜ[k] w)) = U.ρ h⁻¹ u ⊗ₜ[k] IndV.mk φ W.ρ h w := by
      have h1 : b.hom (IndV.mk φ V.ρ 1 (u ⊗ₜ[k] w)) = u ⊗ₜ[k] IndV.mk φ W.ρ 1 w := by
        have h0 : Rep.indResHomEquiv φ V (MonoidalCategory.tensorObj U (Rep.ind φ W)) b = jU :=
          LinearEquiv.apply_symm_apply _ _
        exact congrArg (fun t => t.hom (u ⊗ₜ[k] w)) h0
      have hh := Rep.hom_comm_apply b h⁻¹ (IndV.mk φ V.ρ 1 (u ⊗ₜ[k] w))
      rw [h1] at hh
      change b.hom (ind φ V.ρ h⁻¹ (IndV.mk φ V.ρ 1 (u ⊗ₜ[k] w))) =
        U.ρ h⁻¹ u ⊗ₜ[k] ind φ W.ρ h⁻¹ (IndV.mk φ W.ρ 1 w) at hh
      rwa [ind_mk, ind_mk, inv_inv, one_mul] at hh
    refine ⟨⟨f, b, ?_, ?_⟩, hf⟩
    · apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro u
      apply IndV.hom_ext
      intro h
      apply LinearMap.ext
      intro w
      change b.hom (f.hom (u ⊗ₜ[k] IndV.mk φ W.ρ h w)) = u ⊗ₜ[k] IndV.mk φ W.ρ h w
      rw [hf, hb, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    · apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply IndV.hom_ext
      intro h
      apply TensorProduct.ext'
      intro u w
      change f.hom (b.hom (IndV.mk φ V.ρ h (u ⊗ₜ[k] w))) = IndV.mk φ V.ρ h (u ⊗ₜ[k] w)
      rw [hb, hf, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  refine ⟨@proj, ?_, ?_⟩
  · intro k H _ _ S _ _ U W tr
    obtain ⟨e, he⟩ := proj S.subtype U (Rep.res S.subtype W)
    have ht (M : Rep k H) (h : H) (x : M) :
        (tr M).hom (IndV.mk S.subtype (Rep.res S.subtype M).ρ h x) = M.ρ h⁻¹ x := by
      have et : tr M = (Rep.indResAdjunction k S.subtype).counit.app M := by
        unfold tr
        rw [Rep.coindResAdjunction_counit_app, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [et]
      change ((Rep.indResHomEquiv S.subtype (Rep.res S.subtype M) M).symm (𝟙 _)).hom _ = _
      simp [Rep.indResHomEquiv]
    have eq : U ◁ tr W = e.hom ≫ tr (U ⊗ W) := by
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro u
      apply IndV.hom_ext
      intro h
      apply LinearMap.ext
      intro w
      change u ⊗ₜ[k] (tr W).hom (IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) =
        (tr (U ⊗ W)).hom (e.hom.hom (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w))
      rw [ht, he]
      symm
      refine (ht (U ⊗ W) h (U.ρ h u ⊗ₜ[k] w)).trans ?_
      change U.ρ h⁻¹ (U.ρ h u) ⊗ₜ[k] W.ρ h⁻¹ w = u ⊗ₜ[k] W.ρ h⁻¹ w
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    exact ⟨e, eq, fun n => by
      rw [eq]
      exact (groupCohomology.functor k H n).map_comp e.hom (tr (U ⊗ W))⟩
  · intro k H _ _ S _ s hs U W u hu v hv
    change ∀ g : H, U.ρ g v = v at hv
    change ∀ g : S, W.ρ g.val u = u at hu
    constructor
    · rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun q _ => by simp [hv]
    · intro g
      rw [map_sum]
      apply Fintype.sum_equiv (MulAction.toPerm g)
      intro q
      let a := s (g • q)
      have ha : a⁻¹ * (g * s q) ∈ S := by
        apply (QuotientGroup.eq (s := S)).mp
        change (QuotientGroup.mk (s (g • q)) : H ⧸ S) = g • (QuotientGroup.mk (s q) : H ⧸ S)
        rw [hs, hs]
      have hwu : W.ρ (g * s q) u = W.ρ a u := by
        have h : W.ρ a (W.ρ (a⁻¹ * (g * s q)) u) = W.ρ a u := congrArg (W.ρ a) (hu ⟨_, ha⟩)
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
        exact h
      rw [← Module.End.mul_apply, ← map_mul]
      change W.ρ (g * s q) u ⊗ₜ[k] U.ρ (g * s q) v = W.ρ a u ⊗ₜ[k] U.ρ a v
      rw [hwu, hv, hv]
