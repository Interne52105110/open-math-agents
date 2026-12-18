import OMAStatements.S_mo_379836
import Mathlib

/-!
Take the constant diagram of the category of natural numbers.
Constant functors at each index give lax cells from the order arrows.
The cell from zero to one has no inverse.
-/

open  CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379836.main) := by
  intro h
  let F := ((Functor.const ℕ).obj (Cat.of ℕ)).toPseudofunctor'
  have eq {a b : ℕ} (u v : a ⟶ b) : u = v := Subsingleton.elim _ _
  have thin {f g : Cat.of ℕ ⟶ Cat.of ℕ} (u v : f ⟶ g) : u = v := by
    ext x
    exact eq _ _
  let η : Lax.LaxTrans F.toLax F.toLax :=
    { app := fun a => ((Functor.const ℕ).obj a.as).toCatHom
      naturality := fun f => ⟨{ app := fun _ => f.as
                                naturality := fun _ _ _ => eq _ _ }⟩
      naturality_naturality := fun _ => thin _ _
      naturality_id := fun _ => thin _ _
      naturality_comp := fun _ _ => thin _ _ }
  let f := (homOfLE (Nat.zero_le 1)).toLoc
  have hi := h _ _ F F η _ _ f
  have bad : (1 : ℕ) ⟶ 0 := (inv (η.naturality f)).toNatTrans.app (0 : ℕ)
  exact Nat.not_succ_le_zero 0 (leOfHom bad)
