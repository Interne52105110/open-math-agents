import OMAStatements.S_mo_358630
import Mathlib

/-!
Evaluate a functor on the canonical arrows from x to g • x.
Conversely transport each action map along the target equality.
The quotient is full and essentially surjective, and faithfulness
amounts to uniqueness of the element carrying one point to another.
-/

open CategoryTheory OMA.S_mo_358630 in
theorem OMA.solution : type_of% @OMA.S_mo_358630.main := by
  constructor
  · intro G X D _ _ _
    let pt : X → ActionGpd G X := fun x => ⟨x⟩
    let arrow (g : G) (x y : X) (h : g • x = y) : pt x ⟶ pt y :=
      (⟨g, h⟩ : {k : G // k • x = y})
    have transport (F : ActionGpd G X ⥤ D) (g : G) (x y : X) (h : g • x = y) :
        F.map (arrow g x y h) = F.map (arrow g x (g • x) rfl) ≫
          eqToHom (congrArg (fun z => F.obj (pt z)) h) := by
      subst y
      simp
    let forward : (ActionGpd G X ⥤ D) → EquivData G X D := fun F =>
      { obj := fun x => F.obj (pt x)
        act := fun g x => F.map (arrow g x (g • x) rfl)
        act_one := by
          intro x
          have h := transport F 1 x x (one_smul G x)
          change F.map (𝟙 (pt x)) = _ at h
          rw [F.map_id] at h
          have h' := congrArg (fun u : F.obj (pt x) ⟶ F.obj (pt x) =>
            u ≫ eqToHom (congrArg (fun z => F.obj (pt z)) (one_smul G x).symm)) h
          simpa using h'.symm
        act_mul := by
          intro g k x
          rw [← Category.assoc, ← F.map_comp]
          have h := transport F (g * k) x _ (mul_smul g k x)
          rw [show arrow k x (k • x) rfl ≫ arrow g (k • x) (g • k • x) rfl =
            arrow (g * k) x _ (mul_smul g k x) from rfl, h]
          simp }
    let back : EquivData G X D → (ActionGpd G X ⥤ D) := fun e =>
      { obj := fun a => e.obj a.val
        map := fun {a b} f => e.act f.val a.val ≫ eqToHom (congrArg e.obj f.property)
        map_id := by
          rintro ⟨x⟩
          change e.act 1 x ≫ eqToHom (congrArg e.obj (one_smul G x)) = _
          rw [e.act_one]
          simp
        map_comp := by
          rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨k, hk⟩ ⟨g, hg⟩
          change k • x = y at hk
          change g • y = z at hg
          subst y z
          change e.act (g * k) x ≫ eqToHom (congrArg e.obj (mul_smul g k x)) =
            (e.act k x ≫ eqToHom rfl) ≫ (e.act g (k • x) ≫ eqToHom rfl)
          rw [e.act_mul]
          simp }
    refine ⟨⟨forward, back, ?_, ?_⟩⟩
    · intro F
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      rintro ⟨x⟩ ⟨y⟩ ⟨g, h⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (transport F g x y h).symm
    · rintro ⟨obj, act, ho, hm⟩
      simp [forward, back, arrow, pt]
  · intro G X _ _
    constructor
    · intro he g x h
      let a : ActionGpd G X := ⟨x⟩
      let f : a ⟶ a := (⟨g, h⟩ : {k : G // k • x = x})
      have hf : f = 𝟙 a := he.faithful.map_injective (Subsingleton.elim _ _)
      exact congrArg (fun u : a ⟶ a => u.val) hf
    · intro free
      refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
      · intro a b f g _
        apply Subtype.ext
        exact inv_mul_eq_one.mp (free (g.val⁻¹ * f.val) a.val (by
          rw [mul_smul, f.property.trans g.property.symm, inv_smul_smul])) |>.symm
      · intro a b f
        have h : Quotient.mk (MulAction.orbitRel G X) b.val =
            Quotient.mk (MulAction.orbitRel G X) a.val := (Discrete.eq_of_hom f).symm
        obtain ⟨g, hg⟩ := Quotient.exact h
        exact ⟨(⟨g, hg⟩ : {k : G // k • a.val = b.val}), Subsingleton.elim _ _⟩
      · rintro ⟨q⟩
        induction q using Quotient.inductionOn with
        | _ x => exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩
