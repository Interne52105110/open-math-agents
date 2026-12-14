import OMAStatements.S_mo_368579
import Mathlib

/-!
Choose an injection into each member from a fixed set of size μ. Equal functions would give an intersection of size at least μ.
-/

open Cardinal OMA.S_mo_368579 in
theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  have bound (α : Type) (μ : Cardinal.{0}) (hμ : μ < #α) (A : Set (Set α))
      (hs : ∀ X ∈ A, #X = #α)
      (hi : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
      #A ≤ (#α) ^ μ := by
    have hex (X : A) : Nonempty (μ.out ↪ X.val) := by
      rw [← Cardinal.le_def, mk_out, hs _ X.property]
      exact hμ.le
    let e := fun X => (hex X).some
    let f : A → μ.out → α := fun X i => (e X i).val
    have hinj : Function.Injective f := by
      intro X Y eq
      by_contra h
      apply (hi _ X.property _ Y.property (fun he => h (Subtype.ext he))).not_ge
      let g : μ.out → ↥(X.val ∩ Y.val : Set α) := fun i =>
        ⟨f X i, (e X i).property, by rw [congrFun eq i]; exact (e Y i).property⟩
      have hg : Function.Injective g := fun i j he =>
        (e X).injective (Subtype.ext (congrArg (fun z : ↥(X.val ∩ Y.val : Set α) => z.val) he))
      simpa only [mk_out] using mk_le_of_injective hg
    simpa only [← power_def, mk_out] using mk_le_of_injective hinj
  have small (α : Type) (h : ∀ μ < #α, (#α) ^ μ ≤ #α) :
      ¬ IsIntersectionallyStrange α := by
    rintro ⟨_, μ, hm, A, hs, ha, hi⟩
    exact ha.not_ge ((bound α μ hm A hs hi).trans (h μ hm))
  refine ⟨fun α μ _ => bound α μ, small, small ℕ ?_⟩
  rw [mk_nat]
  intro μ h
  lift μ to ℕ using h
  exact power_nat_le le_rfl
