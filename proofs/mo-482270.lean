import OMAStatements.S_mo_482270
import Mathlib

/-!
Extract the unique value at each nonbasepoint and extend back by sending the basepoint to none. Both naturality laws follow by injectivity of some.
-/

open OMA.S_mo_482270 in
theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  classical
  have hex (X Y : Type) (x₀ : X) (f : ActiveMap X (Option Y) x₀ none)
      (x : {x : X // x ≠ x₀}) : ∃ y, f.toFun x.val = some y := by
    cases h : f.toFun x.val with
    | none => exact (x.property (f.active _ h)).elim
    | some y => exact ⟨y, rfl⟩
  choose e he using hex
  have bij (X Y : Type) (x₀ : X) : Function.Bijective (e X Y x₀) := by
    constructor
    · intro f g h
      have hh : f.toFun = g.toFun := by
        funext x
        by_cases hx : x = x₀
        · subst x
          rw [f.map_pt, g.map_pt]
        · exact (he X Y x₀ f ⟨x, hx⟩).trans (by rw [h, ← he])
      cases f
      cases g
      congr
    · intro g
      let f : ActiveMap X (Option Y) x₀ none :=
        ⟨fun x => if h : x = x₀ then none else some (g ⟨x, h⟩), by simp, by
          intro x hx
          by_contra hn
          simp [hn] at hx⟩
      refine ⟨f, ?_⟩
      funext x
      exact Option.some.inj ((he X Y x₀ f x).symm.trans (dif_neg x.property))
  refine ⟨fun X Y x => Equiv.ofBijective _ (bij X Y x), he, ?_, ?_⟩
  · intro X Y Z x g f
    funext a
    apply Option.some.inj
    refine (he X Z x _ a).symm.trans ?_
    change Option.map g (f.toFun a.val) = some (g (e X Y x f a))
    rw [he]
    rfl
  · intro X₁ X₂ Y x₁ x₂ h f
    funext a
    exact Option.some.inj ((he X₁ Y x₁ (compActive f h) a).symm.trans
      (he X₂ Y x₂ f (restrictActive h a)))
