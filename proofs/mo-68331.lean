import OMAStatements.S_mo_68331
import Mathlib

/-!
Membership in the stabilizer of `q` for the pullback action unfolds to
`q (g.symm ∘ x) = q x` for all `x`; substituting `x := g ∘ x` gives the stated form.
Conjugation by `e` matches the stabilizers of `q` and of its transport.
For matrices, `GL n R ≃* ((n → R) ≃ₗ[R] (n → R))` acts by `mulVec`, and the subgroup
is the preimage of the isometry group under this isomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_68331.main := by
  constructor
  · intro R _ M _ _ N _ _ I A q
    have key : ∀ g : M ≃ₗ[R] M, g ∈ OMA.S_mo_68331.isometries q ↔
        ∀ x, q (fun j => g.symm (x j)) = q x := fun g => by
      change (fun x => q (fun j => g.symm (x j))) = q ↔ _
      exact funext_iff
    refine ⟨fun g => ?_, fun e => ?_⟩
    · rw [key]
      constructor
      · intro h x
        have := h (fun j => g (x j))
        simp only [LinearEquiv.symm_apply_apply] at this
        exact this.symm
      · intro h x
        have := h (fun j => g.symm (x j))
        simp only [LinearEquiv.apply_symm_apply] at this
        exact this.symm
    · have key2 : ∀ h : N ≃ₗ[R] N, h ∈ OMA.S_mo_68331.isometries (OMA.S_mo_68331.transport e q) ↔
          ∀ y : I → N, q (fun j => e.symm (h.symm (y j))) = q (fun j => e.symm (y j)) := fun h => by
        change (fun x => OMA.S_mo_68331.transport e q (fun j => h.symm (x j))) =
          OMA.S_mo_68331.transport e q ↔ _
        exact funext_iff
      ext h
      rw [Subgroup.mem_map, key2]
      constructor
      · rintro ⟨g, hg, rfl⟩ y
        have hfun : (fun j => e.symm (((OMA.S_mo_68331.conjugate e).toMonoidHom g).symm (y j))) =
            fun j => g.symm (e.symm (y j)) := by
          funext j
          exact e.symm_apply_apply _
        rw [hfun]
        exact (key g).1 hg (fun j => e.symm (y j))
      · intro hh
        refine ⟨(OMA.S_mo_68331.conjugate e).symm h, ?_, MulEquiv.apply_symm_apply _ _⟩
        rw [key]
        intro x
        have := hh (fun j => e (x j))
        simp only [LinearEquiv.symm_apply_apply] at this
        exact this
  · intro R _ n _ _ I A q
    let φ : Matrix.GeneralLinearGroup n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
      Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R))
    have key : ∀ g : (n → R) ≃ₗ[R] (n → R), g ∈ OMA.S_mo_68331.isometries q ↔
        ∀ x, q (fun j => g (x j)) = q x := fun g => by
      change (fun x => q (fun j => g.symm (x j))) = q ↔ _
      rw [funext_iff]
      constructor
      · intro h x
        have := h (fun j => g (x j))
        simp only [LinearEquiv.symm_apply_apply] at this
        exact this.symm
      · intro h x
        have := h (fun j => g.symm (x j))
        simp only [LinearEquiv.apply_symm_apply] at this
        exact this.symm
    refine ⟨(OMA.S_mo_68331.isometries q).map
      (φ.symm : ((n → R) ≃ₗ[R] (n → R)) →* Matrix.GeneralLinearGroup n R), fun g => ?_,
      ⟨(φ.symm.subgroupMap (OMA.S_mo_68331.isometries q)).symm⟩⟩
    change g ∈ (OMA.S_mo_68331.isometries q).map φ.symm.toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, key]
    exact Iff.rfl
