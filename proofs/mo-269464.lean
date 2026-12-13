import OMAStatements.S_mo_269464
import Mathlib

/-!
Use uniqueness of the right adjoint and whisker the resulting isomorphism.
The pairing identity follows by exchanging the two finite sums.
-/

open CategoryTheory OMA.S_mo_269464 in
theorem OMA.solution : type_of% @OMA.S_mo_269464.main := by
  constructor
  · intro C D _ _ e
    refine ⟨⟨e.toAdjunction⟩, ?_⟩
    rintro R ⟨h⟩
    let i := Adjunction.rightAdjointUniq h e.toAdjunction
    exact ⟨⟨i⟩, ⟨CategoryTheory.Functor.isoWhiskerLeft e.functor i ≪≫ e.unitIso.symm⟩,
      ⟨CategoryTheory.Functor.isoWhiskerRight i e.functor ≪≫ e.counitIso⟩⟩
  · intro K X Y _ _ _ E f g
    change (∑ y, (∑ x, E x y * f x) * g y) = ∑ x, f x * ∑ y, E x y * g y
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
