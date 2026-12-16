import OMAStatements.S_mo_150123
import Mathlib

/-!
The constant integer theory has diagonal restrictions, subtraction and zero
connecting maps. Additivity forces the group on the empty complex to vanish.
-/

open CategoryTheory CategoryTheory.Limits Opposite Topology Set Metric OMA.S_mo_150123 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150123.main) := by
  intro h
  let F : AbsoluteTheory ordinary smallCW := {
    H := fun _ => (Functor.const _).obj (AddCommGrpCat.of ℤ)
    homotopy := by intros; rfl
    boundary := fun _ _ _ => 0
    naturality := by intros; simp
    exact_pair := by
      intro s _ n p
      change ℤ × ℤ at p
      change p.1 - p.2 = (0 : ℤ) ↔ ∃ z : ℤ, (z, z) = p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (sub_eq_zero.mp hp).symm rfl⟩
      · rintro ⟨z, rfl⟩
        exact sub_self z
    exact_intersection := by
      intro s _ n x
      change (0 : ℤ) = 0 ↔ ∃ p : ℤ × ℤ, p.1 - p.2 = x
      exact ⟨fun _ => ⟨(x, 0), sub_zero x⟩, fun _ => rfl⟩
    exact_union := by
      intro s _ n x
      change (x, x) = ((0, 0) : ℤ × ℤ) ↔ ∃ _ : ℤ, (0 : ℤ) = x
      exact ⟨fun e => ⟨0, (congrArg Prod.fst e).symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
  }
  let c : CWComplex (univ : Set Empty) := {
    cell := fun _ => Empty
    map := fun _ i => i.elim
    source_eq := fun _ i => i.elim
    continuousOn := fun _ i => i.elim
    continuousOn_symm := fun _ i => i.elim
    pairwiseDisjoint' := by intro i; exact i.2.elim
    mapsTo' := fun _ i => i.elim
    closed' := by
      intro A _ _
      rw [show A = ∅ by ext x; exact x.elim]
      exact isClosed_empty
    union' := by ext x; exact x.elim
  }
  let X : smallCW.FullSubcategory :=
    ⟨TopCat.of Empty, inferInstance, c, inferInstanceAs (Countable (Σ _ : ℕ, Empty)),
      0, fun _ _ => inferInstanceAs (IsEmpty Empty)⟩
  obtain ⟨E, ha, ⟨e⟩, _⟩ := h.1 F
  let Y := (includeFull smallCW_le_cw).obj X
  have hc : Nonempty (IsColimit (Cofan.mk (TopCat.of Empty)
      (fun _ : Empty => 𝟙 (TopCat.of Empty)))) := by
    refine ⟨Cofan.IsColimit.mk _ (fun t => TopCat.ofHom ⟨Empty.elim, continuous_of_discreteTopology⟩)
      (by intro t i; cases i) ?_⟩
    intro t m _
    exact TopCat.ext fun x => Empty.elim x
  have hi := (ha Empty (fun _ => Y) Y (fun _ => 𝟙 Y) hc 0).1
  let a := (e.iso 0).app (op X)
  have he : a.hom (0 : ℤ) = a.hom (1 : ℤ) := hi (funext fun i => i.elim)
  exact zero_ne_one (α := ℤ) ((ConcreteCategory.bijective_of_isIso a.hom).1 he)
