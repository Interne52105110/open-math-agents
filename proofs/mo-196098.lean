import OMAStatements.S_mo_196098
import Mathlib

/-!
Choose a transcendence basis from the coefficient set. Its independence
is unchanged by algebraic extension of the base. Every algebraically closed
test field admits a compatible embedding of the finite extension.
-/

open OMA.S_mo_196098 in
theorem OMA.solution : type_of% @OMA.S_mo_196098.main := by
  intro k _ _ n I _ x _ K _ _ _
  have bound (F G L : Type) [Field F] [Field G] [Field L] [Algebra F L] [Algebra G L]
      (ind : ∀ (T : Type) (v : T → L), AlgebraicIndependent F v → AlgebraicIndependent G v)
      (s : Set L) :
      Algebra.trdeg F (Algebra.adjoin F s) ≤ Algebra.trdeg G (Algebra.adjoin G s) := by
    let A := Algebra.adjoin F s
    let u := ((↑) : A → L) ⁻¹' s
    have hu : Algebra.adjoin F u = ⊤ := Algebra.adjoin_adjoin_coe_preimage
    have : Algebra.IsAlgebraic (Algebra.adjoin F u) A := by
      rw [hu]
      exact ⟨fun z => isAlgebraic_algebraMap (⟨z, trivial⟩ : (⊤ : Subalgebra F A))⟩
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) u
    let v : t → Algebra.adjoin G s := fun i => ⟨i.val.val, Algebra.subset_adjoin (ht i.property)⟩
    have hv : AlgebraicIndependent G v := by
      apply AlgebraicIndependent.of_comp (Algebra.adjoin G s).val
      exact ind t _ (hb.1.map' (f := A.val) Subtype.val_injective)
    exact hb.cardinalMk_eq_trdeg.symm.le.trans hv.cardinalMk_le_trdeg
  have compare (val : ∀ (L : Type) [Field L], Algebra k L → (Set L → Cardinal) → WithBot ℕ∞) :
      (⨆ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L),
        val L ((algebraMap K L).comp (algebraMap k K)).toAlgebra
          (fun s => Algebra.trdeg K (Algebra.adjoin K s))) =
      ⨆ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L),
        val L ((algebraMap k L).comp (algebraMap k k)).toAlgebra
          (fun s => Algebra.trdeg k (Algebra.adjoin k s)) := by
    let test (F : Type) [Field F] [Algebra k F] (L : Type) [Field L] [Algebra F L] :=
      val L ((algebraMap F L).comp (algebraMap k F)).toAlgebra
        (fun s => Algebra.trdeg F (Algebra.adjoin F s))
    have eq (L : Type) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
        test K L = test k L := by
      have ha : ((algebraMap K L).comp (algebraMap k K)).toAlgebra =
          ((algebraMap k L).comp (algebraMap k k)).toAlgebra := by
        apply Algebra.algebra_ext
        intro b
        exact IsScalarTower.algebraMap_apply k K L b |>.symm
      apply congrArg₂ (val L) ha
      funext s
      exact le_antisymm
        (bound K k L (fun _ _ => (Algebra.IsAlgebraic.algebraicIndependent_iff k K).mpr) s)
        (bound k K L (fun _ _ => (Algebra.IsAlgebraic.algebraicIndependent_iff k K).mp) s)
    change (⨆ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsAlgClosed L), test K L) =
      ⨆ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L), test k L
    apply le_antisymm
    · refine iSup_le fun L => iSup_le fun f => iSup_le fun a => iSup_le fun c => ?_
      let b := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
      have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact (eq L).le.trans (le_iSup_of_le L (le_iSup_of_le f
        (le_iSup_of_le b (le_iSup_of_le c le_rfl))))
    · refine iSup_le fun L => iSup_le fun f => iSup_le fun a => iSup_le fun c => ?_
      let e : K →ₐ[k] L := IsAlgClosed.lift
      let b := e.toRingHom.toAlgebra
      have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun z => (e.commutes z).symm
      exact (eq L).symm.le.trans (le_iSup_of_le L (le_iSup_of_le f
        (le_iSup_of_le b (le_iSup_of_le c le_rfl))))
  let val (L : Type) [Field L] (a : Algebra k L) (d : Set L → Cardinal) :=
    let _ : Algebra k L := a
    let y := x.map (fun b => HahnSeries.map b (algebraMap k L))
    ⨆ (g : Mat n (LaurentSeries L)) (_ : points I g) (_ : integral (g⁻¹ * y * g)),
      ⨅ (h : Mat n (LaurentSeries L)) (_ : points I h) (_ : integral h),
        (↑(Cardinal.toENat (d {b : L | ∃ i j m, ((g * h) i j).coeff m = b})) :
          WithBot ℕ∞)
  exact compare val
