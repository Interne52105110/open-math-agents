import OMAStatements.S_mo_415535
import Mathlib

/-! A field that is constant along arrows is constant on the classes of the generated equivalence
relation. Conversely, give each cell the datum of a chosen known cell of its class (and `0` when the
class has no known cell): the consistency hypothesis makes this independent of the choice. -/

theorem OMA.solution : type_of% @OMA.S_mo_415535.main := by
  classical
  intro Cell arrow known data
  constructor
  · rintro ⟨field, hk, ha⟩ x y hx hy hxy
    have hconst : ∀ u v, Relation.EqvGen arrow u v → field u = field v := by
      intro u v huv
      induction huv with
      | rel a b hab => linarith [ha a b hab]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    rw [← hk x hx, ← hk y hy]
    exact hconst x y hxy
  · intro h
    refine ⟨fun x => if hx : ∃ k, k ∈ known ∧ Relation.EqvGen arrow x k
      then data hx.choose else 0, ?_, ?_⟩
    · intro x hx
      have hex : ∃ k, k ∈ known ∧ Relation.EqvGen arrow x k :=
        ⟨x, hx, Relation.EqvGen.refl x⟩
      dsimp only
      rw [dif_pos hex]
      exact (h x _ hx hex.choose_spec.1 hex.choose_spec.2).symm
    · intro x y hxy
      dsimp only
      by_cases hex : ∃ k, k ∈ known ∧ Relation.EqvGen arrow x k
      · have hey : ∃ k, k ∈ known ∧ Relation.EqvGen arrow y k :=
          ⟨hex.choose, hex.choose_spec.1,
            Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)) hex.choose_spec.2⟩
        rw [dif_pos hex, dif_pos hey]
        exact sub_eq_zero.mpr (h _ _ hey.choose_spec.1 hex.choose_spec.1
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hey.choose_spec.2)
            (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)) hex.choose_spec.2)))
      · have hey : ¬ ∃ k, k ∈ known ∧ Relation.EqvGen arrow y k := by
          rintro ⟨k, hk, hyk⟩
          exact hex ⟨k, hk, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hxy) hyk⟩
        rw [dif_neg hex, dif_neg hey]
        exact sub_self 0
