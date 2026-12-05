import OMAStatements.S_mo_36576
import Mathlib

/-!
The forward direction is a specialisation. Conversely, for f : a ⟶ b let c be the vertex 0 of a;
then c ≫ f is a vertex of b, so restriction along c ≫ f is bijective on each fibre, and so is
restriction along c. Since restriction along c ≫ f is restriction along f followed by restriction
along c, restriction along f is injective and surjective.
-/

open CategoryTheory Simplicial Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_36576.main := by
  intro X Y p
  constructor
  · intro H b y i
    exact H _ y
  · intro H a b f y
    let c := SimplexCategory.const ⦋0⦌ a 0
    have Hc : Function.Bijective (OMA.S_mo_36576.restrict p (c ≫ f) (y := y)) :=
      H b y (f.toOrderHom 0)
    have Ha := H a (Y.map f.op y) 0
    have hX : ∀ x : X.obj (op b), X.map c.op (X.map f.op x) = X.map (c ≫ f).op x := by
      intro x
      rw [op_comp, Functor.map_comp_apply]
    constructor
    · intro x₁ x₂ h
      apply Hc.1
      apply Subtype.ext
      have h' := congrArg (fun x => X.map c.op x.val) h
      change X.map (c ≫ f).op x₁.val = X.map (c ≫ f).op x₂.val
      rw [← hX, ← hX]
      exact h'
    · intro x'
      have hξ : p.app (op ⦋0⦌) (X.map c.op x'.val) = Y.map (c ≫ f).op y := by
        have h1 := (OMA.S_mo_36576.restrict p c x').property
        rw [op_comp, Functor.map_comp_apply]
        exact h1
      obtain ⟨x, hx⟩ := Hc.2 ⟨X.map c.op x'.val, hξ⟩
      refine ⟨x, Ha.1 (Subtype.ext ?_)⟩
      have hx' := congrArg Subtype.val hx
      change X.map c.op (X.map f.op x.val) = X.map c.op x'.val
      rw [hX]
      exact hx'
