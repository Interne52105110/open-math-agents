import OMAStatements.S_mo_299652
import Mathlib

/-!
Induction preserves mixedness and the vanishing coordinate.
A scaled basis wedge realizes any integer in that coordinate.
-/

open OMA.S_mo_299652 in
theorem OMA.solution : type_of% @OMA.S_mo_299652.main := by
  intro g i j ne I G τ sur f hf
  have gen : ∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0 := by
    intro x h
    induction h with
    | ker x hx => rw [hx]; exact ⟨fun _ _ _ => ⟨rfl,rfl⟩,rfl⟩
    | bp =>
      rw [hf]
      simp [mixed,coord,wedge3,eX,eY]
    | prod x y _ _ hx hy =>
      rw [τ.map_mul]
      refine ⟨?_, ?_⟩
      · intro a b c
        simp [ext3Add,(hx.1 a b c).1,(hx.1 a b c).2,(hy.1 a b c).1,(hy.1 a b c).2]
      · change coord i j (τ.toFun x) + coord i j (τ.toFun y) = 0
        rw [hx.2,hy.2,add_zero]
    | inv x _ hx =>
      rw [τ.map_inv]
      refine ⟨?_, ?_⟩
      · intro a b c
        simp [ext3Neg,(hx.1 a b c).1,(hx.1 a b c).2]
      · change -coord i j (τ.toFun x) = 0
        rw [hx.2,neg_zero]
  refine ⟨gen,?_,?_⟩
  · intro m
    obtain ⟨x,hx⟩ := sur (ext3Scale m (wedge3 (eX i) (eX j) (eY i)))
    refine ⟨x,?_⟩
    rw [hx]
    simp [mixed,coord,ext3Scale,wedge3,eX,eY,ne,Ne.symm ne]
  · intro x y h hg
    have z := (gen _ hg).2
    rw [τ.map_mul,τ.map_inv] at z
    change -coord i j (τ.toFun x) + coord i j (τ.toFun y) = 0 at z
    omega
