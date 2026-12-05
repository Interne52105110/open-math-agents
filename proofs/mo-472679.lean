import OMAStatements.S_mo_472679
import Mathlib

/-!
(⇐) If x = A y then ρ g (A y) = A (B y) lies in the range of A, which is H.
(⇒) Over the PID ℤ, H has a basis indexed by Fin r with r = finrank H ≤ n. Let e : H ≃ ℤ^r be
the coordinate map and A = H.subtype ∘ e⁻¹ (injective, range H). Since ρ g preserves H, its
restriction to H gives B = e ∘ (ρ g)|_H ∘ e⁻¹ with ρ g ∘ A = A ∘ B; B is unique since A is
injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hH
    obtain ⟨r, bH⟩ := H.basisOfPid (Pi.basisFun ℤ (Fin n))
    have hr : r ≤ n := by
      have h1 := Submodule.finrank_le H
      rw [Module.finrank_eq_card_basis bH, Fintype.card_fin, Module.finrank_fin_fun] at h1
      exact h1
    let e := bH.equivFun
    let A : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ℤ) := H.subtype ∘ₗ e.symm.toLinearMap
    have hinj : Function.Injective A := fun a b h => e.symm.injective (Subtype.ext h)
    refine ⟨r, hr, A, hinj, ?_, fun g => ?_⟩
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm),
        Submodule.range_subtype]
    · let B : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
        e.toLinearMap ∘ₗ ((ρ g).toLinearMap.restrict (hH g)) ∘ₗ e.symm.toLinearMap
      have hB : (ρ g).toLinearMap.comp A = A.comp B := by
        apply LinearMap.ext
        intro y
        simp [A, B]
      refine ⟨B, hB, fun B' hB' => LinearMap.ext fun y => hinj ?_⟩
      have h1 := LinearMap.congr_fun hB' y
      have h2 := LinearMap.congr_fun hB y
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, h2]
  · rintro ⟨r, _, A, _, hA, hB⟩ g x hx
    rw [← hA] at hx ⊢
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨B, hB, _⟩ := hB g
    have h := LinearMap.congr_fun hB y
    simp only [LinearMap.comp_apply] at h
    exact LinearMap.mem_range.mpr ⟨B y, h.symm⟩
