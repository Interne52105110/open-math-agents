import OMAStatements.S_mo_470657
import Mathlib

/-!
Part 1: the connection D s = ds + s dx on the trivial line bundle over ℝ is not of the form
ds + ρ_*(ω) s, since ZeroLie is the zero space, so ρ_*(ω) vanishes; test on the constant section 1.
Part 2: with A = D 1, the Leibniz rule gives D s = ds + A s, and the form
ω (x, t) (v, τ) = A x v + t⁻¹ τ is a smooth equivariant connection form on X × ℝˣ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470657.main := by
  refine ⟨?_, ?_⟩
  · have hne : ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 := by simp
    have hd : ∀ s : OMA.S_mo_470657.Section ℝ, ∀ x, DifferentiableAt ℝ s.val x :=
      fun s x => (s.property.differentiable hne).differentiableAt
    have hsm : ∀ s : OMA.S_mo_470657.Section ℝ, ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x => fderiv ℝ s.val x + s.val x • ContinuousLinearMap.id ℝ ℝ) :=
      fun s => (s.property.fderiv_right (m := ↑(⊤ : ℕ∞)) (le_of_eq rfl)).add
        (s.property.smul contDiff_const)
    obtain ⟨D, hD⟩ : ∃ D : OMA.S_mo_470657.Section ℝ → OMA.S_mo_470657.Form ℝ,
        ∀ s x v, (D s).val x v = fderiv ℝ s.val x v + s.val x * v :=
      ⟨fun s => ⟨_, hsm s⟩, fun s x v => by simp⟩
    refine ⟨D, ⟨?_, ?_⟩, ?_⟩
    · intro s t x v
      rw [hD, hD, hD]
      dsimp only
      rw [fderiv_add (hd s x) (hd t x)]
      change fderiv ℝ s.val x v + fderiv ℝ t.val x v + (s.val x + t.val x) * v = _
      ring
    · intro a s x v
      rw [hD, hD]
      dsimp only
      rw [fderiv_mul (hd a x) (hd s x)]
      change a.val x * fderiv ℝ s.val x v + s.val x * fderiv ℝ a.val x v
        + a.val x * s.val x * v = _
      ring
    · intro ω ρstar h
      have h1 := h ⟨fun _ => 1, contDiff_const⟩ 0 1
      rw [hD] at h1
      dsimp only at h1
      have h0 : ρstar (ω 0 1) = 0 := by rw [Subsingleton.elim (ω 0 1) 0, map_zero]
      rw [h0] at h1
      linarith
  · intro X _ _ D hD
    obtain ⟨-, hleib⟩ := hD
    obtain ⟨one, hone⟩ : ∃ o : OMA.S_mo_470657.Section X, ∀ y, o.val y = 1 :=
      ⟨⟨fun _ => 1, contDiff_const⟩, fun _ => rfl⟩
    refine ⟨fun p => ((D one).val p.1).comp (ContinuousLinearMap.fst ℝ X ℝ)
      + p.2⁻¹ • ContinuousLinearMap.snd ℝ X ℝ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact ((((D one).property.comp contDiff_fst).clm_comp contDiff_const).contDiffOn).add
        ((contDiffOn_snd.inv fun p hp => hp).smul contDiffOn_const)
    · intro x g h v
      change (D one).val x v.1 + ((↑(g * h) : ℝ))⁻¹ * (v.2 * h)
        = (D one).val x v.1 + (g : ℝ)⁻¹ * v.2
      rw [Units.val_mul]
      linear_combination ((g : ℝ)⁻¹ * v.2) * inv_mul_cancel₀ h.ne_zero
    · intro x g ξ
      change (D one).val x 0 + (g : ℝ)⁻¹ * (g * ξ) = ξ
      rw [map_zero, zero_add, inv_mul_cancel_left₀ g.ne_zero]
    · intro s x v
      have hs : (⟨s.val * one.val, s.property.mul one.property⟩ : OMA.S_mo_470657.Section X)
          = s := Subtype.ext (funext fun y => by simp [hone])
      have h1 := hleib s one x v
      rw [hs] at h1
      rw [h1, hone]
      change _ = _ + ((D one).val x v + ((1 : ℝ))⁻¹ * 0) * s.val x
      ring
