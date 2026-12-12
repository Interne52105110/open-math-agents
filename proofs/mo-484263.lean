import OMAStatements.S_mo_484263
import Mathlib

/-!
Powers die in the quotient and in every target of exponent dividing n.
Apply quotient lifting and use representatives for uniqueness.
-/

open OMA.S_mo_484263 in
theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  let S := (powMonoidHom n : G →* G).range
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective S y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
  · intro H _ φ h
    have hs : S ≤ φ.ker := by
      rintro _ ⟨x, rfl⟩
      change φ (x ^ n) = 1
      rw [map_pow, h]
    refine ⟨QuotientGroup.lift S φ hs, fun _ => rfl, ?_⟩
    intro ψ hψ
    apply MonoidHom.ext
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective S y
    exact hψ g
  · intro K _ N
    let T := (powMonoidHom n : K →* K).range
    have hs : S ≤ T.comap N := by
      rintro _ ⟨x, rfl⟩
      exact ⟨N x, (map_pow N x n).symm⟩
    exact ⟨QuotientGroup.map S T N hs, fun _ => rfl⟩
