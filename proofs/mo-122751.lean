import OMAStatements.S_mo_122751
import Mathlib

/-!
Split the middle space into the range of the outgoing map and its kernel. Exactness identifies the latter with the incoming range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  have split (k A B : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) (g : B →ₗ[k] A)
      (h : Function.Exact f g) : Nonempty (B ≃ₗ[k] g.range × f.range) := by
    obtain ⟨e⟩ := quotient_prod_linearEquiv g.ker
    exact ⟨e.symm.trans (g.quotKerEquivRange.prodCongr
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h)))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g h ha
    have hz (y : B) : y = 0 := by
      obtain ⟨x, rfl⟩ := (h y).mp (Subsingleton.elim _ _)
      rw [Subsingleton.elim x 0, map_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro k A B _ _ _ _ _ f g h ha
    obtain ⟨e⟩ := split k A B f g h
    refine ⟨Module.Finite.of_injective e.toLinearMap e.injective, ?_⟩
    rw [e.finrank_eq, Module.finrank_prod]
    have h₁ := f.finrank_range_le
    have h₂ := g.range.finrank_le
    omega
  · intro k A B _ _ _ _ _ f g h hf hg
    obtain ⟨e⟩ := split k A B f g h
    exact ⟨e.trans ((LinearEquiv.ofTop g.range (LinearMap.range_eq_top.mpr hg)).prodCongr
      (LinearEquiv.ofInjective f hf).symm)⟩