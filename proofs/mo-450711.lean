import OMAStatements.S_mo_450711
import Mathlib

/-!
Projection onto the second factor embeds the kernel into K. It is onto exactly
when the Schur complement vanishes. The remaining dimension count follows by substitution.
-/

open OMA.S_mo_450711 in
theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hc
  subst k
  constructor
  · let S := LinearMap.ker (block B C D)
    let p : S →ₗ[ℂ] K := (LinearMap.snd ℂ U K).comp S.subtype
    have eqs (v : S) : v.val.1 = -B (p v) ∧ C v.val.1 + D (p v) = 0 := by
      have h := LinearMap.mem_ker.mp v.property
      change (v.val.1 + B (p v), C v.val.1 + D (p v)) = (0, 0) at h
      exact ⟨eq_neg_of_add_eq_zero_left (congrArg Prod.fst h), congrArg Prod.snd h⟩
    constructor
    · intro h
      have hin : Function.Injective p := by
        intro v w e
        exact Subtype.ext (Prod.ext (by rw [(eqs v).1, (eqs w).1, e]) e)
      have hs : Function.Surjective p := by
        apply LinearMap.range_eq_top.mp
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hin]
        exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hin) h
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := hs x
      have hv := (eqs v).2
      rw [(eqs v).1, map_neg] at hv
      exact (neg_add_eq_zero.mp hv).symm
    · rintro rfl
      apply LinearMap.finrank_le_finrank_of_surjective (f := p)
      intro x
      refine ⟨⟨(-B x, x), LinearMap.mem_ker.mpr ?_⟩, rfl⟩
      simp [block]
  · rw [← hc]
    simp
