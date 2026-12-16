import OMAStatements.S_mo_162640
import Mathlib

/-!
Coefficients determine every representing map by evaluation at the identity.
Translation is isometric, and a single nonzero coefficient bounds the stabilizer inside a compact set.
-/

open OMA.S_mo_162640 Filter MeasureTheory in
open scoped ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_162640.main := by
  intro G _ _ _ _ _ _ _ n
  let V := StrongDual ℂ (GroupL1 G)
  have one (f : V) : dualTranslate 1 f = f := by
    ext u
    change f (Lp.compMeasurePreserving (fun y : G => (1 : G)⁻¹ * y)
      (measurePreserving_mul_left Measure.haar 1⁻¹) u) = f u
    simpa only [inv_one,one_mul] using! congrArg f (Lp.compMeasurePreserving_id_apply u)
  have mul (g x : G) (f : V) :
      dualTranslate x (dualTranslate g f) = dualTranslate (g*x) f := by
    ext u
    have e := Lp.compMeasurePreserving_comp_apply u
      (measurePreserving_mul_left Measure.haar x⁻¹)
      (measurePreserving_mul_left Measure.haar g⁻¹)
    simp only [Function.comp_def,← mul_assoc,← mul_inv_rev] at e
    exact congrArg f e.symm
  have bound (f : V) (x : G) : ‖coefficient n f x‖ ≤ ‖n‖ * ‖f‖ := by
    apply (n.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    exact (f.le_opNorm (translate x u)).trans_eq (congrArg (‖f‖ * ·)
      ((Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left Measure.haar x⁻¹)).norm_map u))
  have eq (T : V →L[ℂ] C₀(G, ℂ)) (h : Represents n T) (f : V) :
      coefficient n f = ⇑(T f) := by
    funext g
    rw [coefficient,← h.1,h.2,mul_one]
  have b (F : C₀(G, ℂ)) (f : V) (e : coefficient n f = ⇑F) :
      ‖F‖ ≤ ‖n‖ * ‖f‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖F x‖ ≤ _
    rw [← e]
    exact bound f x
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro hn
    let L : V →ₗ[ℂ] C₀(G, ℂ) :=
      { toFun := fun f => ⟨⟨coefficient n f,(hn f).1⟩,(hn f).2⟩
        map_add' := by
          intro f g
          ext x
          change n (dualTranslate x (f+g)) = n (dualTranslate x f) + n (dualTranslate x g)
          rw [← map_add]
          rfl
        map_smul' := by
          intro c f
          ext x
          change n (dualTranslate x (c • f)) = c • n (dualTranslate x f)
          rw [← map_smul]
          rfl }
    let T := L.mkContinuous ‖n‖ (fun f => b (L f) f rfl)
    refine ⟨T,⟨fun f => congrArg n (one f),fun f g x => congrArg n (mul g x f)⟩,?_⟩
    intro U hu
    ext f x
    exact congrFun (eq U hu f).symm x
  · rintro ⟨T,hT,_⟩ f
    rw [eq T hT f]
    exact ⟨map_continuous _,zero_at_infty _⟩
  · intro T ht
    refine le_antisymm (T.opNorm_le_bound (norm_nonneg n) (fun f => b _ f (eq T ht f)))
      (n.opNorm_le_bound (norm_nonneg T) ?_)
    intro f
    rw [← ht.1]
    exact ((T f).toBCF.norm_coe_le_norm 1).trans (T.le_opNorm f)
  · intro h hn
    obtain ⟨f,hf⟩ : ∃ f, n f ≠ 0 := by
      by_contra! he
      exact hn (ContinuousLinearMap.ext he)
    have cl : IsClosed {g : G | ∀ v, coefficient n v g = n v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_eq (h v).1 continuous_const
    obtain ⟨K,hK,hs⟩ := mem_cocompact.mp
      ((h f).2 (isClosed_singleton.isOpen_compl.mem_nhds
        (show (0 : ℂ) ∈ ({n f} : Set ℂ)ᶜ from hf.symm)))
    apply hK.of_isClosed_subset cl
    intro g hg
    by_contra he
    exact hs he (hg f)
