import OMAStatements.S_mo_454344
import Mathlib

/-!
Take the sum and the residue of the second coordinate.
The kernel is exactly the given relation, and representatives give surjectivity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  let P := LinearMap.range f
  let F : X × X →ₗ[R] X × (X ⧸ P) :=
    (LinearMap.fst R X X + LinearMap.snd R X X).prod (P.mkQ.comp (LinearMap.snd R X X))
  have hs : Function.Surjective F := by
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := P.mkQ_surjective y
    exact ⟨(x - z, z), Prod.ext (sub_add_cancel x z) rfl⟩
  have hk : OMA.S_mo_454344.pushoutRel R I X f = LinearMap.ker F := by
    apply SetLike.ext
    rintro ⟨x, y⟩
    change (∃ i, (f i, -f i) = (x, y)) ↔ (x + y, P.mkQ y) = (0, 0)
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨add_neg_cancel _, P.neg_mem ⟨i, rfl⟩⟩
    · rintro ⟨h, i, rfl⟩
      exact ⟨-i, by rw [map_neg, neg_neg, eq_neg_of_add_eq_zero_left h]⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (F.quotKerEquivOfSurjective hs), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
