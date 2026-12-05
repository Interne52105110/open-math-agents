import OMAStatements.S_mo_439215
import Mathlib

/-!
The automorphisms mapping `R` onto itself form a subgroup containing every `s a`, so every
element of the generated group permutes the finite set `R`. Since `R` spans, such an element is
determined by its restriction to `R`, so the generated group is finite and cannot surject onto
an infinite group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439215.main := by
  intro V _ _ R s hR hspan himg _ _ G _ _ ⟨f, hf⟩
  let P : Subgroup (V ≃ₗ[ℝ] V) :=
    { carrier := {w | (w : V → V) '' R = R}
      mul_mem' := by
        intro a b ha hb
        have ha' : (a : V → V) '' R = R := ha
        have hb' : (b : V → V) '' R = R := hb
        change ((a * b : V ≃ₗ[ℝ] V) : V → V) '' R = R
        rw [show ((a * b : V ≃ₗ[ℝ] V) : V → V) = a ∘ b from rfl, Set.image_comp, hb', ha']
      one_mem' := by
        change ((1 : V ≃ₗ[ℝ] V) : V → V) '' R = R
        rw [LinearEquiv.coe_one, Set.image_id]
      inv_mem' := by
        intro a ha
        have ha' : (a : V → V) '' R = R := ha
        change ((a⁻¹ : V ≃ₗ[ℝ] V) : V → V) '' R = R
        calc ((a⁻¹ : V ≃ₗ[ℝ] V) : V → V) '' R
            = ((a⁻¹ : V ≃ₗ[ℝ] V) : V → V) '' ((a : V → V) '' R) := by rw [ha']
          _ = R := a.toEquiv.symm_image_image R }
  have hle : Subgroup.closure (Set.range s) ≤ P := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact himg a
  have hmapsto : ∀ w : Subgroup.closure (Set.range s), ∀ r : R,
      (w : V ≃ₗ[ℝ] V) r ∈ R := fun w r => by
    have h : ((w : V ≃ₗ[ℝ] V) : V → V) '' R = R := hle w.2
    exact h.subset ⟨r, r.2, rfl⟩
  let Φ : Subgroup.closure (Set.range s) → (R → R) := fun w r => ⟨(w : V ≃ₗ[ℝ] V) r, hmapsto w r⟩
  have hinj : Function.Injective Φ := by
    intro w1 w2 h
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on hspan
    intro r hr
    exact congrArg (fun φ => (φ ⟨r, hr⟩ : V)) h
  have : Finite R := hR.to_subtype
  have : Finite (Subgroup.closure (Set.range s)) := Finite.of_injective Φ hinj
  have : Finite G := Finite.of_surjective f hf
  exact not_finite G
