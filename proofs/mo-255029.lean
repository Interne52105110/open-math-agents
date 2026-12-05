import OMAStatements.S_mo_255029
import Mathlib

/-!
An endpoint-orbit isomorphism clearly kills both cross composites. Conversely, if an isomorphism
of middle terms kills them, the kernel and cokernel properties produce endomorphisms of the
endpoints, which are mutually inverse by cancelling the mono `i` and the epi `p`.
When `Hom(A, B) = 0` the cross composites vanish automatically.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_255029.main := by
  intro D _ _ A B e f
  have L : OMA.S_mo_255029.EndpointOrbit e f →
      ∃ h : e.V ≅ f.V, e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0 := by
    rintro ⟨a, -, h, h1, -⟩
    refine ⟨h, ?_, ?_⟩
    · rw [← Category.assoc, h1, Category.assoc, f.zero, comp_zero]
    · have h3 : f.i ≫ h.inv = a.inv ≫ e.i := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [← Category.assoc, h3, Category.assoc, e.zero, comp_zero]
  have R : (∃ h : e.V ≅ f.V, e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0) →
      OMA.S_mo_255029.EndpointOrbit e f := by
    rintro ⟨h, h1, h2⟩
    obtain ⟨α, hα⟩ := f.lift (e.i ≫ h.hom) (by rw [Category.assoc]; exact h1)
    obtain ⟨α', hα'⟩ := e.lift (f.i ≫ h.inv) (by rw [Category.assoc]; exact h2)
    obtain ⟨β, hβ⟩ := e.desc (h.hom ≫ f.p) h1
    obtain ⟨β', hβ'⟩ := f.desc (h.inv ≫ e.p) h2
    have := e.mono_i
    have := f.mono_i
    have := e.epi_p
    have := f.epi_p
    have e1 : α ≫ α' = 𝟙 A := (cancel_mono e.i).mp (by
      rw [Category.assoc, hα', ← Category.assoc, hα, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp])
    have e2 : α' ≫ α = 𝟙 A := (cancel_mono f.i).mp (by
      rw [Category.assoc, hα, ← Category.assoc, hα', Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp])
    have e3 : β ≫ β' = 𝟙 B := (cancel_epi e.p).mp (by
      rw [← Category.assoc, hβ, Category.assoc, hβ', ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp, Category.comp_id])
    have e4 : β' ≫ β = 𝟙 B := (cancel_epi f.p).mp (by
      rw [← Category.assoc, hβ', Category.assoc, hβ, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id])
    exact ⟨⟨α, α', e1, e2⟩, ⟨β, β', e3, e4⟩, h, hα.symm, hβ.symm⟩
  exact ⟨⟨L, R⟩, fun hz => ⟨fun ⟨h⟩ => R ⟨h, hz _, hz _⟩, fun ⟨_, _, h, _, _⟩ => ⟨h⟩⟩⟩
