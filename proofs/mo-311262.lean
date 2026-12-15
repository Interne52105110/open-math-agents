import OMAStatements.S_mo_311262
import Mathlib

/-!
Split the first factor along the kernel. On the complement, the images
of a basis are independent by perfectness, so every coefficient of a
kernel tensor has vanishing p-th power. A dual functional detects the
obstruction even without perfectness.
-/

open scoped TensorProduct DualNumber in
open OMA.S_mo_311262 TensorProduct LinearMap Module Polynomial DualNumber in
theorem OMA.solution : type_of% @OMA.S_mo_311262.main := by
  classical
  have necessary {k R V : Type} [Field k] [CommRing R] [Algebra k R]
      [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (f : V →ₛₗ[frobenius k p] V) (hs : Function.Surjective (baseChangeMap (R := R) p f)) :
      f = 0 ∨ alphaP k R p = ⊥ := by
    by_cases h : ∀ v, f v = 0
    · exact .inl (LinearMap.ext h)
    push Not at h
    obtain ⟨v, hv⟩ := h
    let K := LinearMap.ker f
    have hn : K.mkQ v ≠ 0 := by
      intro he
      exact hv (Submodule.Quotient.mk_eq_zero K |>.mp he)
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one k hn
    let L := (TensorProduct.lid k R).toLinearMap.comp ((d.comp K.mkQ).rTensor R)
    have annih (x : K ⊗[k] R) : L (baseChangeMap p f x).val = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul a b =>
        change L (a.val ⊗ₜ[k] b) = 0
        have ha : K.mkQ a.val = 0 := Submodule.Quotient.mk_eq_zero K |>.mpr a.property
        simp [L, ha]
    right
    apply eq_bot_iff.mpr
    intro r hr
    change r ^ p = 0 at hr
    have hh : v ⊗ₜ[k] r ∈ LinearMap.ker (frobTensor p f) := by
      simp [frobTensor, hr]
    obtain ⟨x, hx⟩ := hs ⟨_, hh⟩
    have he := annih x
    rw [hx] at he
    change r = 0
    change d (Submodule.Quotient.mk v) = 1 at hd
    simpa [L, hd] using he
  have splitKer {k R V : Type} [Field k] [CommRing R] [Algebra k R]
      [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (f : V →ₛₗ[frobenius k p] V) (hs : Function.Surjective (frobenius k p))
      (W : Submodule k V) (hw : IsCompl (LinearMap.ker f) W) :
      ∃ e : ((LinearMap.ker f ⊗[k] R) × (W ⊗[k] alphaP k R p)) ≃ₗ[k]
        LinearMap.ker (frobTensor (R := R) p f), ∀ x, e (x, 0) = baseChangeMap p f x := by
    let K := LinearMap.ker f
    let A := alphaP k R p
    let B := baseChangeMap (R := R) p f
    let C := TensorProduct.map W.subtype A.subtype
    let D := W.subtype.rTensor R
    let P := (K.projectionOnto W hw).rTensor R
    let Q := (W.projectionOnto K hw.symm).rTensor R
    have hc (z : W ⊗[k] A) : C z ∈ LinearMap.ker (frobTensor p f) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | tmul w a =>
        have ha : a.val ^ p = 0 := a.property
        simp [C, frobTensor, ha]
    let E := B.coprod (C.codRestrict _ hc)
    have eb (x : K ⊗[k] R) : E (x, 0) = B x := by simp [E]
    have pb (x : K ⊗[k] R) : P (B x).val = x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul w r =>
        change P (w.val ⊗ₜ[k] r) = _
        simp [P, Submodule.projectionOnto_apply_left]
    have pc (z : W ⊗[k] A) : P (C z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul w r => simp [P, C, Submodule.projectionOnto_apply_right]
    have inj : Function.Injective E := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ he
      have hh : (B x).val + C y = (B x').val + C y' := congrArg Subtype.val he
      have hx := congrArg P hh
      simp only [map_add, pb, pc, add_zero] at hx
      subst x'
      have hy := TensorProduct.map_injective_of_flat_flat W.subtype A.subtype
        W.subtype_injective A.subtype_injective (add_left_cancel hh)
      rw [hy]
    refine ⟨LinearEquiv.ofBijective E ⟨inj, ?_⟩, eb⟩
    have decomp (z : V ⊗[k] R) : (B (P z)).val + D (Q z) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, Submodule.coe_add]
        rw [add_add_add_comm, hx, hy]
      | tmul v r =>
        rw [show P (v ⊗ₜ[k] r) = K.projectionOnto W hw v ⊗ₜ[k] r by simp [P],
          show D (Q (v ⊗ₜ[k] r)) = W.projection K hw.symm v ⊗ₜ[k] r by
            simp [D, Q]]
        change K.projection W hw v ⊗ₜ[k] r + _ = _
        rw [← TensorProduct.add_tmul, Submodule.projection_add_projection_eq_self hw]
    intro z
    have hz : frobTensor p f (D (Q z.val)) = 0 := by
      have ht := congrArg (frobTensor p f) (decomp z.val)
      rw [map_add, LinearMap.mem_ker.mp (B (P z.val)).property, zero_add] at ht
      exact ht.trans (LinearMap.mem_ker.mp z.property)
    let b := Basis.ofVectorSpace k W
    let j : W →+ V := f.toAddMonoidHom.comp W.subtype.toAddMonoidHom
    have hj : Function.Injective j := by
      intro x y he
      have hm : (x-y).val ∈ K := by
        change f (x.val - y.val) = 0
        rw [map_sub, sub_eq_zero]
        exact he
      exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp hw.disjoint _ hm (x-y).property))
    have li := b.linearIndependent.map_of_surjective_injectiveₛ (frobenius k p) j hs hj
      (fun c w => map_smulₛₗ f c w.val)
    let L := b.constr k (j ∘ b)
    have hl : Function.Injective L := b.injective_constr_of_linearIndependent li
    obtain ⟨c, he⟩ := TensorProduct.eq_repr_basis_left b (Q z.val)
    rw [← he] at hz
    have eq : L.rTensor R (∑ i ∈ c.support, b i ⊗ₜ[k] (c i ^ p)) = 0 := by
      simpa [Finsupp.sum, D, frobTensor, L, j] using hz
    have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := R) L hl
    have ez := hi (eq.trans (map_zero (L.rTensor R)).symm)
    have mem (i) : c i ∈ A := by
      by_cases h : i ∈ c.support
      · have ht := congrArg (fun t => TensorProduct.equivFinsuppOfBasisLeft b t i) ez
        change c i ^ p = 0
        simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, h] using ht
      · rw [Finsupp.notMem_support_iff.mp h]
        exact A.zero_mem
    refine ⟨(P z.val, ∑ i ∈ c.support, b i ⊗ₜ[k] (⟨c i, mem i⟩ : A)), Subtype.ext ?_⟩
    change (B (P z.val)).val + C _ = z.val
    have h := decomp z.val
    rw [← he] at h
    simpa [C, D, Finsupp.sum] using h
  have bij {k R V : Type} [Field k] [CommRing R] [Algebra k R]
      [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (f : V →ₛₗ[frobenius k p] V) (hs : Function.Surjective (frobenius k p)) :
      Function.Bijective (baseChangeMap (R := R) p f) ↔ f = 0 ∨ alphaP k R p = ⊥ := by
    refine ⟨fun h => necessary p f h.2, fun h => ?_⟩
    obtain ⟨W, hw⟩ := (LinearMap.ker f).exists_isCompl
    obtain ⟨e, he⟩ := splitKer (R := R) p f hs W hw
    refine ⟨fun x y hxy => (Prod.mk.inj (e.injective ((he x).trans
      (hxy.trans (he y).symm)))).1, ?_⟩
    intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    refine ⟨x, ?_⟩
    have hy : y = 0 := by
      induction y using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul w a =>
        rcases h with h | h
        · have hw0 : w = 0 := Subtype.ext (Submodule.disjoint_def.mp hw.disjoint w.val
            (by simp [h]) w.property)
          rw [hw0, zero_tmul]
        · have ha : a = 0 := Subtype.ext (show a.val ∈ (⊥ : Submodule k R) from h ▸ a.property)
          rw [ha, tmul_zero]
    rw [hy, he]
  refine ⟨?_, fun p _ _ _ f hs => bij p f hs, ?_, ?_⟩
  · intro k R V _ _ _ _ _ p _ _ _ f hs
    constructor
    · obtain ⟨W, hw⟩ := (LinearMap.ker f).exists_isCompl
      obtain ⟨e, he⟩ := splitKer (R := R) p f hs W hw
      intro x y h
      exact (Prod.mk.inj (e.injective ((he x).trans (h.trans (he y).symm)))).1
    · intro W hw
      obtain ⟨e, _⟩ := splitKer (R := R) p f hs W hw
      exact ⟨e.symm⟩
  · intro k R V _ _ _ _ _ p _ _ _ f hs
    have iffA : alphaP k R p = ⊥ ↔ Function.Injective (frobenius R p) := by
      constructor
      · intro h x y he
        have hm : x-y ∈ alphaP k R p := by
          change frobenius R p (x-y) = 0
          rw [map_sub, he, sub_self]
        rw [h] at hm
        exact sub_eq_zero.mp hm
      · intro h
        exact eq_bot_iff.mpr fun x hx => h (show frobenius R p x = frobenius R p 0 by
          rw [map_zero]; exact hx)
    rw [bij p f hs, iffA, Function.Bijective]
    tauto
  · intro k _ p hp _
    constructor
    · refine ⟨k[X], inferInstance, inferInstance, inferInstance, ?_, ?_⟩
      · apply eq_bot_iff.mpr
        intro x hx
        exact (isNilpotent_iff_eq_zero.mp (show IsNilpotent x from ⟨p, hx⟩))
      · intro h
        obtain ⟨x, hx⟩ := h X
        change x ^ p = X at hx
        have he := congrArg natDegree hx
        rw [natDegree_pow, natDegree_X] at he
        exact hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right he)
    · let _ : CharP k[ε] p := charP_of_injective_algebraMap' k p
      have ha : alphaP k k[ε] p ≠ ⊥ := by
        intro h
        have he : (ε : k[ε]) ∈ alphaP k k[ε] p :=
          pow_eq_zero_of_le hp.out.two_le eps_pow_two
        rw [h] at he
        exact one_ne_zero (show (1 : k) = 0 from congrArg TrivSqZeroExt.snd
          (show (ε : k[ε]) = 0 from he))
      refine ⟨k[ε], inferInstance, inferInstance, inferInstance, ha, fun h => ?_⟩
      have hf := (necessary p _ h.2).resolve_right ha
      have he := LinearMap.congr_fun hf 1
      exact one_ne_zero ((map_one (frobenius k p)).symm.trans he)
