import OMAStatements.S_mo_492915
import Mathlib

/-!
The statement is false as formalised: in any category with a zero object, the zero object is
indecomposable in the sense used here, so it is a coproduct of n zero objects for every n, and
the uniqueness clause would give a bijection Fin n = Fin (n + 1). To refute the universal
statement we take k = Q and A = PUnit (the zero ring) with the trivial grading. All modules over
the zero ring are trivial, so every morphism of cochain complexes is an isomorphism and the
category of cochain complexes is equivalent to the one-point category; that one-point category
(with morphisms in any universe) is then a derived category. In it every object is zero.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492915.main) := by
  intro h
  have hsub : ∀ M : ModuleCat.{0} PUnit.{1}, Subsingleton M := fun M => Module.subsingleton PUnit M
  have hCsub : ∀ (X Y : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ) (f g : X ⟶ Y), f = g := by
    intro X Y f g
    ext i x
    exact @Subsingleton.elim _ (hsub _) _ _
  have hW : HomologicalComplex.quasiIso (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ) ≤
      MorphismProperty.isomorphisms _ := by
    intro X Y f _
    exact (⟨⟨0, hCsub _ _ _ _, hCsub _ _ _ _⟩⟩ : IsIso f)
  let hGr : GradedAlgebra (fun _ : ℤ => (⊤ : Submodule ℚ PUnit.{1})) :=
    { one_mem := Submodule.mem_top
      mul_mem := by
        intros
        exact Submodule.mem_top
      decompose' := fun x => DirectSum.of _ 0 ⟨x, Submodule.mem_top⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => DFinsupp.ext fun _ => Subsingleton.elim _ _ }
  let cD : Category PUnit.{2} :=
    { Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit }
  let L : @Functor (CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ) _ PUnit.{2} cD :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit }
  have hL : L.IsEquivalence :=
    { faithful := ⟨fun _ => hCsub _ _ _ _⟩
      full := ⟨fun _ => ⟨0, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨(HasZeroObject.zero :
        ∃ X : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ, IsZero X).choose,
          ⟨{ hom := PUnit.unit, inv := PUnit.unit }⟩⟩⟩ }
  let hDC : HasDerivedCategory (ModuleCat.{0} PUnit.{1}) :=
    @MorphismProperty.HasLocalization.mk _ _ _ PUnit.{2} cD L
      (Functor.IsLocalization.of_isEquivalence L _ hW)
  have hks := fun hZ hFC => @h ℚ PUnit.{1} _ _ _ (fun _ => ⊤) hGr hDC hZ hFC
  have hE : ∀ (X Y : OMA.S_mo_492915.Dfd ℚ PUnit.{1}) (f g : X ⟶ Y), f = g :=
    fun _ _ _ _ => ObjectProperty.hom_ext _ rfl
  have hU : ∀ X Y : OMA.S_mo_492915.Dfd ℚ PUnit.{1}, Unique (X ⟶ Y) :=
    fun _ _ => ⟨⟨ObjectProperty.homMk PUnit.unit⟩, fun _ => hE _ _ _ _⟩
  have hIZ : ∀ X : OMA.S_mo_492915.Dfd ℚ PUnit.{1}, IsZero X :=
    fun X => ⟨fun Y => ⟨hU X Y⟩, fun Y => ⟨hU Y X⟩⟩
  have hP : ∀ X : DerivedCategory (ModuleCat.{0} PUnit.{1}),
      OMA.S_mo_492915.HasFiniteDimensionalTotalCohomology ℚ PUnit.{1} X := by
    intro X
    refine ⟨Set.finite_empty.subset fun n hn =>
      hn (@ModuleCat.isZero_of_subsingleton _ _ _ (hsub _)), fun n => ?_⟩
    intro M
    have : Subsingleton M := hsub _
    let _ : Module ℚ M := ModuleCat.moduleOfAlgebraModule (k := ℚ) M
    exact Module.Finite.of_finite
  let X0 : OMA.S_mo_492915.Dfd ℚ PUnit.{1} := ⟨PUnit.unit, hP _⟩
  have hZ : HasZeroObject (OMA.S_mo_492915.Dfd ℚ PUnit.{1}) := ⟨⟨X0, hIZ X0⟩⟩
  have hFC : HasFiniteCoproducts (OMA.S_mo_492915.Dfd ℚ PUnit.{1}) :=
    ⟨fun _ => ⟨fun F => HasColimit.mk
      ⟨{ pt := X0
         ι := { app := fun _ => (hU _ _).default
                naturality := fun _ _ _ => hE _ _ _ _ } },
       { desc := fun _ => (hU _ _).default
         fac := fun _ _ => hE _ _ _ _
         uniq := fun _ _ _ => hE _ _ _ _ }⟩⟩⟩
  obtain ⟨n, Y, -, -, huniq⟩ := hks hZ hFC X0
  obtain ⟨e, -⟩ := huniq (n + 1) (fun _ => X0) (fun _ Y _ _ => Or.inl (hIZ Y))
    ⟨{ hom := (hU _ _).default
       inv := (hU _ _).default
       hom_inv_id := hE _ _ _ _
       inv_hom_id := hE _ _ _ _ }⟩
  have := Fintype.card_congr e
  simp at this
