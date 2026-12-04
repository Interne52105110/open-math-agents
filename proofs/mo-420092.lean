import OMAStatements.S_mo_420092
import Mathlib

/-!
Core fact: if every map `f ↦ F.map f.op u` is bijective, these maps form a
`RepresentableBy` structure. Part (1) and (2) follow from it and from
`RepresentableBy.homEquiv_eq`; part (3) uses that the Yoneda embedding is fully faithful.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_420092.main := by
  intro C _ F
  have K : ∀ (R : C) (u : F.obj (Opposite.op R)),
      (∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u)) →
      ∃ rep : F.RepresentableBy R, ∀ (X : C) (f : X ⟶ R), rep.homEquiv f = F.map f.op u :=
    fun R u h => ⟨{ homEquiv := fun {X} => Equiv.ofBijective _ (h X)
                    homEquiv_comp := fun f g => by simp }, fun _ _ => rfl⟩
  refine ⟨⟨fun hF => ?_, fun ⟨R, u, h⟩ => ?_⟩, fun R u => ⟨fun ⟨e, he⟩ X => ?_, fun h => ?_⟩,
    fun R S e₁ e₂ => ⟨Yoneda.fullyFaithful.preimageIso (e₁ ≪≫ e₂.symm)⟩⟩
  · refine ⟨F.reprX, F.representableBy.homEquiv (𝟙 _), fun X a =>
      ⟨F.representableBy.homEquiv.symm a, ?_, fun g (hg : F.map g.op _ = a) => ?_⟩⟩
    · show F.map (F.representableBy.homEquiv.symm a).op _ = a
      rw [← Functor.RepresentableBy.homEquiv_eq, Equiv.apply_symm_apply]
    · rw [← Functor.RepresentableBy.homEquiv_eq] at hg
      rw [← hg, Equiv.symm_apply_apply]
  · obtain ⟨rep, -⟩ := K R u (fun X => (Function.bijective_iff_existsUnique _).2 (h X))
    exact rep.isRepresentable
  · subst he
    let rep : F.RepresentableBy R := Functor.representableByEquiv.symm e
    have hfun : (fun f : X ⟶ R => F.map f.op (yonedaEquiv e.hom)) =
        (rep.homEquiv : (X ⟶ R) → F.obj (Opposite.op X)) := by
      funext f
      rw [rep.homEquiv_eq]
      rfl
    rw [hfun]
    exact rep.homEquiv.bijective
  · obtain ⟨rep, hrep⟩ := K R u h
    refine ⟨rep.toIso, ?_⟩
    change rep.homEquiv (𝟙 R) = u
    rw [hrep]
    simp
