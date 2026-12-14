import OMAStatements.S_mo_396619
import Mathlib

/-!
Project to the upper block and use the nondegenerate trace pairing to project again.
The unrestricted cocycle equation makes every cocycle a coboundary by fixing an index.
-/

open OMA.S_mo_396619 in
theorem OMA.solution : type_of% @OMA.S_mo_396619.main := by
  classical
  constructor
  · intro K _ n _ _
    let π : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K →ₗ[K] Matrix n n K :=
      { toFun := fun M => M.val.toBlocks₁₁
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have equiv (g : GL n K) (M : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K) :
        π (slConjAction glToSL g M) = g.val * π M * (g⁻¹).val := by
      change ((glToSL g).val * M.val *
        ((Matrix.SpecialLinearGroup.toGL (glToSL g))⁻¹).val).toBlocks₁₁ =
        g.val * M.val.toBlocks₁₁ * (g⁻¹).val
      rw [← map_inv, ← map_inv]
      let d (a : GL n K) := Matrix.diagonal fun _ : Unit => (Matrix.det a.val)⁻¹
      change (Matrix.fromBlocks g.val 0 0 (d g) * M.val *
        Matrix.fromBlocks (g⁻¹).val 0 0 (d g⁻¹)).toBlocks₁₁ = _
      conv_lhs => arg 1; lhs; rhs; rw [← Matrix.fromBlocks_toBlocks M.val]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      rfl
    refine ⟨?_, ?_, π, fun _ => rfl, equiv⟩
    · intro a b h
      apply Units.ext
      exact congrArg (fun z : Matrix.SpecialLinearGroup (n ⊕ Unit) K => z.val.toBlocks₁₁) h
    · intro a b h
      exact congrArg π h
  · intro K _ n _ _ G L hL hnd
    constructor
    ·
      let π : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K →ₗ[K] Matrix n n K :=
        { toFun := fun M => M.val.toBlocks₁₁
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have equiv (g : GL n K) (M : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K) :
          π (slConjAction glToSL g M) = g.val * π M * (g⁻¹).val := by
        change ((glToSL g).val * M.val *
          ((Matrix.SpecialLinearGroup.toGL (glToSL g))⁻¹).val).toBlocks₁₁ =
          g.val * M.val.toBlocks₁₁ * (g⁻¹).val
        rw [← map_inv, ← map_inv]
        let d (a : GL n K) := Matrix.diagonal fun _ : Unit => (Matrix.det a.val)⁻¹
        change (Matrix.fromBlocks g.val 0 0 (d g) * M.val *
          Matrix.fromBlocks (g⁻¹).val 0 0 (d g⁻¹)).toBlocks₁₁ = _
        conv_lhs => arg 1; lhs; rhs; rw [← Matrix.fromBlocks_toBlocks M.val]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
        rfl
      let T : Matrix n n K →ₗ[K] Module.Dual K L :=
        { toFun := fun X =>
            { toFun := fun Y => (X * Y.val).trace
              map_add' := fun Y Z => by
                change (X * (Y.val + Z.val)).trace = _
                rw [Matrix.mul_add, Matrix.trace_add]
              map_smul' := fun c Y => by
                change (X * (c • Y.val)).trace = c • (X * Y.val).trace
                rw [Matrix.mul_smul, Matrix.trace_smul] }
          map_add' := fun X Y => by
            ext Z
            change ((X + Y) * Z.val).trace = (X * Z.val).trace + (Y * Z.val).trace
            rw [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c X => by
            ext Z
            change ((c • X) * Z.val).trace = c • (X * Z.val).trace
            rw [Matrix.smul_mul, Matrix.trace_smul] }
      let F : L →ₗ[K] Module.Dual K L := T.comp L.toSubmodule.subtype
      have inj : Function.Injective F := by
        apply (injective_iff_map_eq_zero F).mpr
        intro X h
        apply Subtype.ext
        exact hnd X.val X.property fun Y hy => DFunLike.congr_fun h (⟨Y,hy⟩ : L)
      have sur : Function.Surjective F :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (Subspace.dual_finrank_eq (K := K) (V := ↥L)).symm).mp inj
      let e := LinearEquiv.ofBijective F ⟨inj,sur⟩
      let r := e.symm.toLinearMap.comp (T.comp π)
      have spec (M) : F (r M) = T (π M) := e.apply_symm_apply _
      refine ⟨r, fun X => e.symm_apply_apply X, ?_⟩
      intro g M
      apply inj
      rw [spec]
      apply LinearMap.ext
      intro Y
      change (π (slConjAction glToSL g.val M) * Y.val).trace =
        (g.val.val * (r M).val * (g.val⁻¹).val * Y.val).trace
      rw [equiv]
      have a (X : Matrix n n K) :
          (g.val.val * X * (g.val⁻¹).val * Y.val).trace =
          (X * ((g.val⁻¹).val * Y.val * g.val.val)).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm g.val.val, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [a,a]
      exact (DFunLike.congr_fun (spec M)
        (⟨_, hL g⁻¹ Y.val Y.property⟩ : L)).symm
    · intro I P
      let ρ := conjAction G.subtype L.toSubmodule hL
      have zero (x : CechH1 P ρ) : x = 0 := by
        induction x using QuotientAddGroup.induction_on with
        | _ α =>
          rw [QuotientAddGroup.eq_zero_iff]
          cases isEmpty_or_nonempty I with
          | inl h =>
            refine ⟨fun _ => 0, ?_⟩
            cases α
            unfold cechCoboundary
            rw [CechZ1.mk.injEq]
            funext i
            exact isEmptyElim i
          | inr h =>
            obtain ⟨k⟩ := h
            refine ⟨fun i => α.toFun i k, ?_⟩
            cases α with
            | mk f hf =>
              unfold cechCoboundary
              rw [CechZ1.mk.injEq]
              funext i j
              exact sub_eq_of_eq_add (hf i j k)
      exact fun x y _ => (zero x).trans (zero y).symm
