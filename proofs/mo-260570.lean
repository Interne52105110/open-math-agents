import OMAStatements.S_mo_260570
import Mathlib

/-!
(1) is Quotient.eq. (2) The point (1/4, 0) is not its own negative, since 1/2 is not an integer.
(3) Every point is twice the point with halved real lifts. (4) theta (1,0) (0,1) = 1 is odd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨fun x y => Quotient.eq, ?_, ?_, ?_⟩
  · refine ⟨(((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 0), fun h => ?_⟩
    have h1 : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = -((1 / 4 : ℝ) : AddCircle (1 : ℝ)) :=
      congrArg Prod.fst h
    rw [eq_neg_iff_add_eq_zero, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · rintro ⟨a, b⟩
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨β, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨(((α / 2 : ℝ) : AddCircle (1 : ℝ)), ((β / 2 : ℝ) : AddCircle (1 : ℝ))), ?_⟩
    simp only [sub_neg_eq_add, Prod.mk_add_mk, ← AddCircle.coe_add, add_halves]
  · rintro ⟨B, hB⟩
    have h : (1 : ℤ) = 2 * B (1, 0) (0, 1) := by
      simpa [OMA.S_mo_260570.theta] using hB (1, 0) (0, 1)
    omega
