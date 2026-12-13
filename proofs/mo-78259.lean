import OMAStatements.S_mo_78259
import Mathlib

/-!
Use the sum norm and extend each character by adding the scalar coordinate. Restriction to the ideal recovers a nonunital character.
-/

open OMA.S_mo_78259 in
theorem OMA.solution : type_of% @OMA.S_mo_78259.main := by
  intro L _ _ _ _
  have split (ψ : L × ℂ → ℂ) (h : IsUnitalChar ψ) (x : L) (z : ℂ) :
      ψ (x,z) = ψ (x,0) + z := by
    have e := h.2.1 (x,0) (z • ((0,1) : L × ℂ))
    rw [h.2.2.1, h.1] at e
    simpa using e
  have extChar (φ : L →ₙₐ[ℂ] ℂ) : IsUnitalChar (fun a => φ a.1 + a.2) := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro a b
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    · intro z a
      simp [map_smul, mul_add]
    · intro a b
      simp [mulU, map_smul]
      ring
  refine ⟨by simp [normU], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    unfold normU
    change ‖a.1 + b.1‖ + ‖a.2 + b.2‖ ≤ _
    linarith [norm_add_le a.1 b.1, norm_add_le a.2 b.2]
  · intro z a
    simp [normU, norm_smul, mul_add]
  · intro a b
    simp only [normU, mulU, norm_mul]
    have h := norm_add_le (a.1 * b.1 + a.2 • b.1) (b.2 • a.1)
    have g := norm_add_le (a.1 * b.1) (a.2 • b.1)
    rw [norm_smul] at h g
    nlinarith [norm_mul_le a.1 b.1]
  · intro φ
    refine ⟨_, ⟨extChar φ, fun x => add_zero _⟩, ?_⟩
    rintro ψ ⟨h,he⟩
    funext ⟨x,z⟩
    rw [split ψ h, he]
  · rintro ⟨x,z⟩
    constructor
    · intro h
      have hz : z = 0 := h Prod.snd ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      refine ⟨hz, fun φ => ?_⟩
      simpa [hz] using h _ (extChar φ)
    · rintro ⟨hz,h⟩ ψ hp
      let φ : L →ₙₐ[ℂ] ℂ :=
        { toFun := fun y => ψ (y,0)
          map_zero' := by
            have e := hp.2.1 0 0
            simpa using! e
          map_add' := fun a b => by simpa using hp.2.1 (a,0) (b,0)
          map_mul' := fun a b => by simpa [mulU] using hp.2.2.2 (a,0) (b,0)
          map_smul' := fun c a => by simpa using hp.2.2.1 c (a,0) }
      change z = 0 at hz
      rw [split ψ hp, show ψ (x,0) = 0 from h φ, hz, add_zero]
