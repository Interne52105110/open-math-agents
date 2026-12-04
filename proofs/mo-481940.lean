import OMAStatements.S_mo_481940
import Mathlib

/-!
Take `D := Arrow C × Bool`, ordered by `(f, x) ≤ (g, y)` iff `f = g` and `x = true → y = true`.
Each arrow `f` gives a two-element chain `(f, false) < (f, true)`, sent by `p` to `f` itself:
`p (f, false) = f.left`, `p (f, true) = f.right`. Objects are covered by identity arrows.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  let inst : PartialOrder (Arrow C × Bool) :=
    { le := fun a b => a.1 = b.1 ∧ (a.2 = true → b.2 = true)
      le_refl := fun _ => ⟨rfl, id⟩
      le_trans := fun _ _ _ hab hbc => ⟨hab.1.trans hbc.1, fun h => hbc.2 (hab.2 h)⟩
      le_antisymm := fun _ _ hab hba => Prod.ext hab.1 (Bool.eq_iff_iff.mpr ⟨hab.2, hba.2⟩) }
  let _cat : SmallCategory (Arrow C × Bool) := Preorder.smallCategory _
  let m : ∀ (f g : Arrow C), f = g → ∀ (x y : Bool), (x = true → y = true) →
      (cond x f.right f.left ⟶ cond y g.right g.left) :=
    fun f g hfg x y hxy => match x, y, hxy with
      | false, false, _ => eqToHom (congrArg (fun a : Arrow C => a.left) hfg)
      | false, true, _ => f.hom ≫ eqToHom (congrArg (fun a : Arrow C => a.right) hfg)
      | true, false, h => absurd (h rfl) Bool.false_ne_true
      | true, true, _ => eqToHom (congrArg (fun a : Arrow C => a.right) hfg)
  refine ⟨Arrow C × Bool, inst,
    { obj := fun d => cond d.2 d.1.right d.1.left
      map := fun {a b} h => m a.1 b.1 (leOfHom h).1 a.2 b.2 (leOfHom h).2
      map_id := fun a => by
        rcases a with ⟨f, x⟩
        cases x <;> simp [m]
      map_comp := fun {a b c} h h' => by
        rcases a with ⟨f, x⟩
        rcases b with ⟨g, y⟩
        rcases c with ⟨k, z⟩
        obtain ⟨h1, h2⟩ : f = g ∧ (x = true → y = true) := leOfHom h
        obtain ⟨h1', h2'⟩ : g = k ∧ (y = true → z = true) := leOfHom h'
        subst h1 h1'
        cases x <;> cases y <;> cases z
        · simp [m]
        · simp [m]
        · exact absurd (h2' rfl) Bool.false_ne_true
        · simp [m]
        · exact absurd (h2 rfl) Bool.false_ne_true
        · exact absurd (h2 rfl) Bool.false_ne_true
        · exact absurd (h2' rfl) Bool.false_ne_true
        · simp [m] }, ?_, ?_⟩
  · intro c
    exact ⟨(Arrow.mk (𝟙 c), false), rfl⟩
  · intro f
    exact ⟨(f, false), (f, true),
      homOfLE (⟨rfl, fun _ => rfl⟩ : f = f ∧ (false = true → true = true)), by simp [m]⟩
