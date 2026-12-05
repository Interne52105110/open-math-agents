import OMAStatements.S_mo_224312
import Mathlib

/-!
The closed nucleus on Ω, `op f q := f ⊔ q`, is an internal nucleus (naturality is the hypothesis
`hsup`, the rest is lattice algebra in a Heyting algebra). Let `j` be the arrow representing it;
naturality of the representation turns `repr X (p ≫ j)` into its restriction along `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224312.main := by
  intro C _ Ω _ hsup N repr repr_natural
  refine ⟨(repr Ω).symm
    { op := fun f q => f ⊔ q
      naturality := fun f g q => hsup g f q
      inflation := fun _ _ => le_sup_right
      idempotence := fun f q => by rw [← sup_assoc, sup_idem]
      meet := fun f q r => sup_inf_left f q r }, fun X Y p f q => ?_⟩
  rw [repr_natural p, Equiv.apply_symm_apply]
  rfl
