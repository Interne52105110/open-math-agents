import OMAStatements.S_mo_204232
import Mathlib

/-!
Let A = im(c♭) and B = im(c♯). Over a field, tensoring is exact and tensors are separated by
functionals, so c lies in the image of A ⊗ W (its class in (V/A) ⊗ W is killed by every
id ⊗ β), then of A ⊗ B; call the preimage c'. The maps c'♭ : B* → A and c'♯ : A* → B are
surjective (restriction of functionals) and transpose to each other, hence injective, hence
linear equivalences. The pairing is ε = (c'♯)⁻¹; its flip is (c'♭)⁻¹, giving both zigzags.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_204232.main := by
  intro K V W _ _ _ _ _ c
  have sepR : ∀ (X Y : Type) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (y : X ⊗[K] Y), (∀ β : Module.Dual K Y,
        TensorProduct.rid K X (TensorProduct.map LinearMap.id β y) = 0) → y = 0 := by
    intro X Y _ _ _ _ y h
    classical
    let b := Module.Basis.ofVectorSpace K Y
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext i
    rw [TensorProduct.equivFinsuppOfBasisRight_apply, map_zero, Finsupp.zero_apply]
    exact h (b.coord i)
  have sepL : ∀ (X Y : Type) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (y : X ⊗[K] Y), (∀ α : Module.Dual K X,
        TensorProduct.lid K Y (TensorProduct.map α LinearMap.id y) = 0) → y = 0 := by
    intro X Y _ _ _ _ y h
    classical
    let b := Module.Basis.ofVectorSpace K X
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    ext i
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.zero_apply]
    exact h (b.coord i)
  set A := LinearMap.range (OMA.S_mo_204232.flat c)
  set B := LinearMap.range (OMA.S_mo_204232.sharp c)
  -- step 1: c comes from A ⊗ W
  have e1 := Module.Flat.rTensor_exact W (LinearMap.exact_subtype_mkQ A)
  obtain ⟨c1, hc1⟩ := (e1 c).1 (by
    apply sepR
    intro β
    have key : ∀ x : V ⊗[K] W, TensorProduct.rid K (V ⧸ A)
        (TensorProduct.map LinearMap.id β (A.mkQ.rTensor W x)) =
        A.mkQ (TensorProduct.rid K V (TensorProduct.map LinearMap.id β x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [key, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range.2 ⟨β, rfl⟩)
  -- step 2: c1 comes from A ⊗ B
  have e2 := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_mkQ B)
  obtain ⟨c', hc'⟩ := (e2 c1).1 (by
    apply sepL
    intro α
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective A.subtype (Submodule.ker_subtype A)
    have hr' : ∀ a : A, r a = a := fun a => LinearMap.congr_fun hr a
    have h1 : ∀ x : A ⊗[K] W, TensorProduct.lid K (W ⧸ B)
        (TensorProduct.map α LinearMap.id (B.mkQ.lTensor A x)) =
        B.mkQ (TensorProduct.lid K W (TensorProduct.map α LinearMap.id x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h2 : ∀ x : A ⊗[K] W, TensorProduct.lid K W (TensorProduct.map α LinearMap.id x) =
        TensorProduct.lid K W (TensorProduct.map (α.comp r) LinearMap.id (A.subtype.rTensor W x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [hr']
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h1, h2, hc1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range.2 ⟨α.comp r, rfl⟩)
  have hc : TensorProduct.map A.subtype B.subtype c' = c := by
    rw [← hc1, ← hc', ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  -- transposition
  have tr0 : ∀ (x : A ⊗[K] B) (α : Module.Dual K A) (β : Module.Dual K B),
      β (TensorProduct.lid K B (TensorProduct.map α LinearMap.id x)) =
      α (TensorProduct.rid K A (TensorProduct.map LinearMap.id β x)) := by
    intro x α β
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have tr : ∀ (α : Module.Dual K A) (β : Module.Dual K B),
      β (OMA.S_mo_204232.sharp c' α) = α (OMA.S_mo_204232.flat c' β) :=
    fun α β => tr0 c' α β
  have genF : ∀ (x : A ⊗[K] B) (β : Module.Dual K W),
      ((TensorProduct.rid K A (TensorProduct.map LinearMap.id (β.comp B.subtype) x) : A) : V) =
      TensorProduct.rid K V (TensorProduct.map LinearMap.id β
        (TensorProduct.map A.subtype B.subtype x)) := by
    intro x β
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  have genS : ∀ (x : A ⊗[K] B) (α : Module.Dual K V),
      ((TensorProduct.lid K B (TensorProduct.map (α.comp A.subtype) LinearMap.id x) : B) : W) =
      TensorProduct.lid K W (TensorProduct.map α LinearMap.id
        (TensorProduct.map A.subtype B.subtype x)) := by
    intro x α
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  have hFs : Function.Surjective (OMA.S_mo_204232.flat c') := by
    intro a
    obtain ⟨β, hβ⟩ := LinearMap.mem_range.1 a.2
    refine ⟨β.comp B.subtype, Subtype.ext ?_⟩
    rw [← hβ]
    exact (genF c' β).trans (by rw [hc]; rfl)
  have hSs : Function.Surjective (OMA.S_mo_204232.sharp c') := by
    intro b
    obtain ⟨α, hα⟩ := LinearMap.mem_range.1 b.2
    refine ⟨α.comp A.subtype, Subtype.ext ?_⟩
    rw [← hα]
    exact (genS c' α).trans (by rw [hc]; rfl)
  have hFi : Function.Injective (OMA.S_mo_204232.flat c') := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    refine LinearMap.ext fun b => ?_
    obtain ⟨α, rfl⟩ := hSs b
    rw [tr, hβ, map_zero, LinearMap.zero_apply]
  have hSi : Function.Injective (OMA.S_mo_204232.sharp c') := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    refine LinearMap.ext fun a => ?_
    obtain ⟨β, rfl⟩ := hFs a
    rw [← tr, hα, map_zero, LinearMap.zero_apply]
  let eF := LinearEquiv.ofBijective (OMA.S_mo_204232.flat c') ⟨hFi, hFs⟩
  let eS := LinearEquiv.ofBijective (OMA.S_mo_204232.sharp c') ⟨hSi, hSs⟩
  have hflip : ∀ a, (eS.symm.toLinearMap : B →ₗ[K] A →ₗ[K] K).flip a = eF.symm a := by
    intro a
    refine LinearMap.ext fun b => ?_
    obtain ⟨α, rfl⟩ := hSs b
    rw [LinearMap.flip_apply, tr]
    change eS.symm (eS α) a = α (eF (eF.symm a))
    rw [eS.symm_apply_apply, eF.apply_symm_apply]
  refine ⟨c', eS.symm.toLinearMap, hc, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hflip]
    exact eF.apply_symm_apply a
  · intro b
    exact eS.apply_symm_apply b
  · exact eS.symm.bijective
  · have h : ⇑((eS.symm.toLinearMap : B →ₗ[K] A →ₗ[K] K).flip) = ⇑eF.symm := funext hflip
    rw [h]
    exact eF.symm.bijective
