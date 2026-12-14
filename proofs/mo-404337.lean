import OMAStatements.S_mo_404337
import Mathlib

/-!
Bounded morphisms preserve satisfaction for pulled back valuations.
Reachable worlds form a countable union of small levels. Shrink one
generated counterframe per invalid formula and take their disjoint union.
-/

open OMA.S_mo_404337 in
theorem OMA.solution : type_of% @OMA.S_mo_404337.main := by
  have sat11 {A : KripkeFrame.{1}} {B : KripkeFrame.{1}} (f : BoundedMorphism A B)
      (V : ℕ → B.World → Prop) (φ : ModalFormula) (x : A.World) :
      satisfies A (fun n y => V n (f.toFun y)) x φ ↔ satisfies B V (f.toFun x) φ := by
    induction φ generalizing x with
    | var => rfl
    | bot => rfl
    | imp _ _ ih ik => simp only [satisfies, ih, ik]
    | box _ ih =>
      rw [satisfies, satisfies]
      constructor
      · intro h y hy
        obtain ⟨z, hz, rfl⟩ := f.back x y hy
        exact (ih z).mp (h z hz)
      · exact fun h y hy => (ih y).mpr (h _ (f.forth x y hy))
  have sub11 {A : KripkeFrame.{1}} {B : KripkeFrame.{1}} (f : BoundedMorphism A B)
      (hf : Function.Injective f.toFun) (φ : ModalFormula) (h : frameValid B φ) :
      frameValid A φ := by
    intro V x
    let W := fun n => Function.extend f.toFun (V n) (fun _ => False)
    have he : (fun n y => W n (f.toFun y)) = V :=
      funext fun n => funext fun y => hf.extend_apply _ _ _
    have ht := (sat11 f W φ x).mpr (h W _)
    rwa [he] at ht
  have sat00 {A : KripkeFrame.{0}} {B : KripkeFrame.{0}} (f : BoundedMorphism A B)
      (V : ℕ → B.World → Prop) (φ : ModalFormula) (x : A.World) :
      satisfies A (fun n y => V n (f.toFun y)) x φ ↔ satisfies B V (f.toFun x) φ := by
    induction φ generalizing x with
    | var => rfl
    | bot => rfl
    | imp _ _ ih ik => simp only [satisfies, ih, ik]
    | box _ ih =>
      rw [satisfies, satisfies]
      constructor
      · intro h y hy
        obtain ⟨z, hz, rfl⟩ := f.back x y hy
        exact (ih z).mp (h z hz)
      · exact fun h y hy => (ih y).mpr (h _ (f.forth x y hy))
  have sub00 {A : KripkeFrame.{0}} {B : KripkeFrame.{0}} (f : BoundedMorphism A B)
      (hf : Function.Injective f.toFun) (φ : ModalFormula) (h : frameValid B φ) :
      frameValid A φ := by
    intro V x
    let W := fun n => Function.extend f.toFun (V n) (fun _ => False)
    have he : (fun n y => W n (f.toFun y)) = V :=
      funext fun n => funext fun y => hf.extend_apply _ _ _
    have ht := (sat00 f W φ x).mpr (h W _)
    rwa [he] at ht
  have sat10 {A : KripkeFrame.{1}} {B : KripkeFrame.{0}} (f : BoundedMorphism A B)
      (V : ℕ → B.World → Prop) (φ : ModalFormula) (x : A.World) :
      satisfies A (fun n y => V n (f.toFun y)) x φ ↔ satisfies B V (f.toFun x) φ := by
    induction φ generalizing x with
    | var => rfl
    | bot => rfl
    | imp _ _ ih ik => simp only [satisfies, ih, ik]
    | box _ ih =>
      rw [satisfies, satisfies]
      constructor
      · intro h y hy
        obtain ⟨z, hz, rfl⟩ := f.back x y hy
        exact (ih z).mp (h z hz)
      · exact fun h y hy => (ih y).mpr (h _ (f.forth x y hy))
  have sub10 {A : KripkeFrame.{1}} {B : KripkeFrame.{0}} (f : BoundedMorphism A B)
      (hf : Function.Injective f.toFun) (φ : ModalFormula) (h : frameValid B φ) :
      frameValid A φ := by
    intro V x
    let W := fun n => Function.extend f.toFun (V n) (fun _ => False)
    have he : (fun n y => W n (f.toFun y)) = V :=
      funext fun n => funext fun y => hf.extend_apply _ _ _
    have ht := (sat10 f W φ x).mpr (h W _)
    rwa [he] at ht
  have gen (F : KripkeFrame.{1}) (φ : ModalFormula) :
      frameValid F φ ↔ ∀ w, frameValid (genSubframe F w) φ := by
    let f (w : F.World) : BoundedMorphism (genSubframe F w) F :=
      ⟨fun x => x.val, fun _ _ h => h, fun x y h => ⟨⟨y, x.property.tail h⟩, h, rfl⟩⟩
    exact ⟨fun h w => sub11 (f w) Subtype.val_injective φ h, fun h V w =>
      (sat11 (f w) V φ ⟨w, .refl⟩).mp (h w _ _)⟩
  have union (I : Type) (F : I → KripkeFrame.{0}) (φ : ModalFormula) :
      frameValid (disjointUnion F) φ ↔ ∀ i, frameValid (F i) φ := by
    let f (i : I) : BoundedMorphism (F i) (disjointUnion F) :=
      ⟨@Sigma.mk I (fun j => (F j).World) i, fun _ _ h => ⟨rfl, h⟩, by
        rintro x ⟨j, y⟩ ⟨h, hy⟩
        change i = j at h
        subst j
        exact ⟨y, hy, rfl⟩⟩
    constructor
    · exact fun h i => sub00 (f i) (by intro x y he; change @Sigma.mk I (fun j => (F j).World) i x = @Sigma.mk I (fun j => (F j).World) i y at he; cases he; rfl) φ h
    · rintro h V ⟨i, x⟩
      exact (sat00 (f i) V φ x).mp (h i _ _)
  have surj (A : KripkeFrame.{1}) (B : KripkeFrame.{0}) (f : BoundedMorphism A B)
      (hf : Function.Surjective f.toFun) (φ : ModalFormula) (h : frameValid A φ) :
      frameValid B φ := by
    intro V y
    obtain ⟨x, rfl⟩ := hf y
    exact (sat10 f V φ x).mp (h _ _)
  refine ⟨gen, union, surj, ?_⟩
  intro F hs
  have reduce (w : F.World) : ∃ G : KripkeFrame.{0}, ∀ φ,
      frameValid G φ ↔ frameValid (genSubframe F w) φ := by
    let step (s : Set F.World) := ⋃ x : s, {y | F.rel x.val y}
    let L : ℕ → Set F.World := Nat.rec {w} (fun _ s => step s)
    have sm (n : ℕ) : Small.{0} ↥(L n) := by
      induction n with
      | zero => change Small.{0} (↥({w} : Set F.World)); infer_instance
      | succ n ih =>
        let f : (Σ x : ↥(L n), {y : F.World // F.rel x.val y}) → ↥(L (n+1)) :=
          fun a => ⟨a.2.val, Set.mem_iUnion.mpr ⟨a.1, a.2.property⟩⟩
        have ss : Small.{0} (Σ x : ↥(L n), {y : F.World // F.rel x.val y}) :=
          @small_sigma _ _ ih (fun x => hs x.val)
        apply small_of_surjective (f := f)
        intro y
        have hy : y.val ∈ step (L n) := y.property
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
        exact ⟨⟨x, y.val, hx⟩, rfl⟩
    have incl : {x | Relation.ReflTransGen F.rel w x} ⊆ ⋃ n, L n := by
      intro x hx
      induction hx with
      | refl => exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩
      | tail h hy ih =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ih
        refine Set.mem_iUnion.mpr ⟨n+1, ?_⟩
        change _ ∈ step (L n)
        exact Set.mem_iUnion.mpr ⟨⟨_, hn⟩, hy⟩
    let A := genSubframe F w
    have su : Small.{0} ↥(⋃ n, L n) := by
      let f : (Σ n : ℕ, ↥(L n)) → ↥(⋃ n, L n) :=
        fun a => ⟨a.2.val, Set.mem_iUnion.mpr ⟨a.1, a.2.property⟩⟩
      have ss : Small.{0} (Σ n : ℕ, ↥(L n)) := @small_sigma _ _ inferInstance sm
      apply small_of_surjective (f := f)
      intro y
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp y.property
      exact ⟨⟨n, y.val, hn⟩, rfl⟩
    have sa : Small.{0} A.World := by
      let emb : A.World → ↥(⋃ n, L n) := fun x => ⟨x.val, incl x.property⟩
      have hin : Function.Injective emb := by
        intro x y he
        exact Subtype.ext (congrArg (fun z : ↥(⋃ n, L n) => z.val) he)
      exact @small_of_injective A.World ↥(⋃ n, L n) su emb hin
    let e : A.World ≃ Shrink.{0} A.World := equivShrink _
    let B : KripkeFrame.{0} := ⟨Shrink.{0} A.World, fun x y => A.rel (e.symm x) (e.symm y)⟩
    let f : BoundedMorphism A B := ⟨e, by
      intro x y h
      change A.rel (e.symm (e x)) (e.symm (e y))
      simpa only [Equiv.symm_apply_apply] using h, by
      intro x y h
      change A.rel (e.symm (e x)) (e.symm y) at h
      rw [Equiv.symm_apply_apply] at h
      exact ⟨_, h, e.apply_symm_apply y⟩⟩
    exact ⟨B, fun φ => ⟨sub10 f e.injective φ, surj A B f e.surjective φ⟩⟩
  choose G hg using reduce
  let I := {φ : ModalFormula // ¬frameValid F φ}
  have bad (i : I) : ∃ w, ¬frameValid (G w) i.val := by
    by_contra! h
    exact i.property ((gen F _).mpr fun w => (hg w _).mp (h w))
  choose w hw using bad
  refine ⟨disjointUnion (fun i => G (w i)), fun φ => ?_⟩
  rw [union]
  constructor
  · intro h
    by_contra hn
    exact hw ⟨φ, hn⟩ (h ⟨φ, hn⟩)
  · exact fun h i => (hg _ _).mpr ((gen F φ).mp h _)
