import OMAStatements.S_mo_177149
import Mathlib

/-!
Cancel the positive norm in the composition estimate. Apply the bound to the complementary projection and to a nonzero family member.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have bound (P : E →L[ℝ] E) (hp : P.comp P = P) (hne : P ≠ 0) : 1 ≤ ‖P‖ := by
    have h := P.opNorm_comp_le P
    rw [hp] at h
    exact le_of_mul_le_mul_left (by simpa using h : ‖P‖ * 1 ≤ ‖P‖ * ‖P‖)
      (norm_pos_iff.mpr hne)
  refine ⟨bound, ?_, ?_⟩
  · intro P hp
    let Q := ContinuousLinearMap.id ℝ E - P
    have hq : Q.comp Q = Q := by
      ext x
      have hx : P (P x) = P x := DFunLike.congr_fun hp x
      simp [Q, hx]
    exact ⟨hq, fun h => bound Q hq (sub_ne_zero.mpr (Ne.symm h))⟩
  · rintro P B hp ⟨m, hm⟩ hb
    exact (bound (P m) (hp m) hm).trans (hb m)
