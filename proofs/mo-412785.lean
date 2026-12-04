import OMAStatements.S_mo_412785
import Mathlib

/-!
A rank-one self-adjoint idempotent is determined by its range (two self-adjoint idempotents with the
same range agree), and every line is the range of its orthogonal projection. So sending a projection
to its range is a bijection onto the lines, which `Projectivization.equivSubmodule` identifies with
the projective space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412785.main := by
  intro n
  let E := OMA.S_mo_412785.Ambient n
  let Φ : OMA.S_mo_412785.Projections n → { H : Submodule ℂ E // Module.finrank ℂ H = 1 } :=
    fun P => ⟨LinearMap.range P.val, P.property.2.2⟩
  have hinj : Function.Injective Φ := by
    intro P Q hPQ
    have hr : LinearMap.range P.val = LinearMap.range Q.val := congrArg Subtype.val hPQ
    obtain ⟨hPi, hPs, -⟩ := P.property
    obtain ⟨hQi, hQs, -⟩ := Q.property
    have h1 : ∀ x, Q.val (P.val x) = P.val x := by
      intro x
      have hm : P.val x ∈ LinearMap.range Q.val := hr ▸ LinearMap.mem_range_self P.val x
      obtain ⟨z, hz⟩ := hm
      rw [← hz]
      exact LinearMap.congr_fun hQi z
    have h2 : ∀ x, P.val (Q.val x) = Q.val x := by
      intro x
      have hm : Q.val x ∈ LinearMap.range P.val := hr ▸ LinearMap.mem_range_self Q.val x
      obtain ⟨z, hz⟩ := hm
      rw [← hz]
      exact LinearMap.congr_fun hPi z
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    calc inner ℂ (P.val x) y = inner ℂ (Q.val (P.val x)) y := by rw [h1]
      _ = inner ℂ (P.val x) (Q.val y) := hQs _ _
      _ = inner ℂ x (P.val (Q.val y)) := hPs _ _
      _ = inner ℂ x (Q.val y) := by rw [h2]
      _ = inner ℂ (Q.val x) y := (hQs _ _).symm
  have hsurj : Function.Surjective Φ := by
    rintro ⟨H, hH⟩
    let p : E →ₗ[ℂ] E := (H.starProjection : E →L[ℂ] E).toLinearMap
    have hrange : LinearMap.range p = H := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact H.starProjection_apply_mem y
      · intro hx
        exact ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩
    have hidem : p.comp p = p := by
      apply LinearMap.ext
      intro x
      exact Submodule.starProjection_eq_self_iff.mpr (H.starProjection_apply_mem x)
    have hsa : ∀ x y, inner ℂ (p x) y = inner ℂ x (p y) := fun x y =>
      Submodule.inner_starProjection_left_eq_right H x y
    exact ⟨⟨p, hidem, hsa, by rw [hrange]; exact hH⟩, Subtype.ext hrange⟩
  refine ⟨(Equiv.ofBijective Φ ⟨hinj, hsurj⟩).trans (Projectivization.equivSubmodule ℂ E).symm, ?_⟩
  intro P
  exact congrArg Subtype.val ((Projectivization.equivSubmodule ℂ E).apply_symm_apply (Φ P))
