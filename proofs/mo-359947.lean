import OMAStatements.S_mo_359947
import Mathlib

/-!
On a two-point space every nonempty open contains the generic point.
Take constant integer functions, and the subsheaf vanishing at the closed
point. Its global sections are trivial but its generic sections are not.
-/

open OMA.S_mo_359947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359947.main) := by
  classical
  intro h
  let _ : TopologicalSpace Bool := {
    IsOpen := fun U => false ∈ U → true ∈ U
    isOpen_univ := fun _ => trivial
    isOpen_inter := fun _ _ ha hb hx => ⟨ha hx.1, hb hx.2⟩
    isOpen_sUnion := by
      intro S hs hx
      obtain ⟨U, hu, hx⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_sUnion.mpr ⟨U, hu, hs U hu hx⟩ }
  have gen (U : Set Bool) (hu : IsOpen U) (x : U) : true ∈ U := by
    rcases x with ⟨_ | _, hx⟩
    · exact hu hx
    · exact hx
  let D (p : Prop) (U : Set Bool) : AddSubgroup (U → ℤ) := {
    carrier := {f | (∀ x y, f x = f y) ∧ (p → ∀ x : U, x.val = false → f x = 0)}
    zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    add_mem' := by
      intro f g hf hg
      exact ⟨fun x y => congrArg₂ (· + ·) (hf.1 x y) (hg.1 x y), fun hp x hx => by
        rw [Pi.add_apply, hf.2 hp x hx, hg.2 hp x hx, add_zero]⟩
    neg_mem' := by
      intro f hf
      exact ⟨fun x y => congrArg Neg.neg (hf.1 x y), fun hp x hx => by
        rw [Pi.neg_apply, hf.2 hp x hx, neg_zero]⟩ }
  let P (p : Prop) : AbPresheaf Bool := {
    sect := fun U => ↥(D p U)
    instAddCommGroup := fun U => inferInstanceAs (AddCommGroup (D p U))
    res := fun {U V} hv => {
      toFun := fun s => ⟨fun x => s.val ⟨x.val, hv x.property⟩,
        fun x y => s.property.1 ⟨x.val,hv x.property⟩ ⟨y.val,hv y.property⟩,
        fun hp x hx => s.property.2 hp ⟨x.val,hv x.property⟩ hx⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    res_id := fun _ _ => rfl
    res_comp := fun _ _ _ => rfl }
  have sh (p : Prop) : IsSheaf (P p) := by
    intro U _ I V ho hc
    have cover (x : U) : ∃ i, x.val ∈ V i := Set.mem_iUnion.mp (hc.symm ▸ x.property)
    choose idx hi using cover
    constructor
    · intro s t he
      apply Subtype.ext
      funext x
      exact congrArg (fun y : D p (V (idx x)) => y.val ⟨x.val, hi x⟩) (he (idx x))
    · intro s he
      let f (x : U) := (s (idx x)).val ⟨x.val, hi x⟩
      have agree (i j : I) (x : V i) (y : V j) : (s i).val x = (s j).val y := by
        let z : ↥(V i ∩ V j) := ⟨true, gen _ (ho i) x, gen _ (ho j) y⟩
        exact ((s i).property.1 x ⟨true,z.property.1⟩).trans
          ((congrArg (fun a : D p (V i ∩ V j) => a.val z) (he i j)).trans
            ((s j).property.1 ⟨true,z.property.2⟩ y))
      have hf : f ∈ D p U := ⟨fun x y => agree (idx x) (idx y) ⟨x.val,hi x⟩ ⟨y.val,hi y⟩,
        fun hp x hx => (s (idx x)).property.2 hp ⟨x.val,hi x⟩ hx⟩
      refine ⟨(⟨f,hf⟩ : D p U), ?_⟩
      intro i
      apply Subtype.ext
      funext x
      let y : U := ⟨x.val, (hc ▸ Set.subset_iUnion V i) x.property⟩
      exact agree (idx y) i ⟨y.val,hi y⟩ x
  have sub : IsSubsheaf (P True) (P False) := by
    refine ⟨sh _, sh _, fun U => {
      toFun := fun s => ⟨s.val, s.property.1, fun h => h.elim⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }, ?_, fun _ _ _ _ => rfl⟩
    intro U _ s t he
    exact Subtype.ext (congrArg (fun a : D False U => a.val) he)
  have lc : IsLocallyConstant (P False) := by
    intro b
    refine ⟨Set.univ, isOpen_univ, trivial, ℤ, inferInstance, fun U _ hu => {
      toFun := fun s => ⟨s.val, fun x => ⟨Set.univ, isOpen_univ, trivial,
        fun y _ => s.property.1 y x⟩⟩
      invFun := fun f => ⟨f.val, ?_, fun h => h.elim⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ _ _ _ _ _ _ => rfl⟩
    intro x y
    have eq (z : U) : f.val ⟨true, gen U hu z⟩ = f.val z := by
      obtain ⟨O,hO,hz,he⟩ := f.property z
      exact he _ (gen O hO ⟨z.val,hz⟩)
    exact (eq x).symm.trans (eq y)
  obtain ⟨W,hw,hf,A,inst,e,_⟩ := h Bool (P True) (P False) sub lc false
  have uniq (s t : D True W) : s = t := by
    apply Subtype.ext
    funext x
    let z : W := ⟨false,hf⟩
    exact ((s.property.1 x z).trans (s.property.2 trivial z rfl)).trans
      ((t.property.1 x z).trans (t.property.2 trivial z rfl)).symm
  let const (a : A) : LocConst Bool A W :=
    ⟨fun _ => a, fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
  have small (a b : A) : a = b := by
    let E := e W (Set.Subset.refl W) hw
    have eq : const a = const b := E.symm.injective (uniq _ _)
    exact congrArg (fun f : LocConst Bool A W => f.val ⟨false,hf⟩) eq
  let U : Set Bool := {true}
  have hu : IsOpen U := fun _ => rfl
  have hs : U ⊆ W := Set.singleton_subset_iff.mpr (hw hf)
  let one : D True U := ⟨fun _ => 1, fun _ _ => rfl, fun _ x hx => by
    have ht : x.val = true := x.property
    exact (Bool.false_ne_true (hx.symm.trans ht)).elim⟩
  have eq : one = (0 : D True U) := by
    apply (e U hs hu).injective
    exact Subtype.ext (funext fun _ => small _ _)
  exact one_ne_zero (α := ℤ) (congrArg (fun s : D True U => s.val ⟨true,rfl⟩) eq)
