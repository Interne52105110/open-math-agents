import OMAStatements.S_mo_94521
import Mathlib

/-!
P is the real line spanned by 1 and I in the first factor: it is I-stable and every imaginary
quaternion orthogonal to I maps P into its orthogonal complement, so P is total with a = I.
L is the first factor H: for any imaginary a, some imaginary b orthogonal to a has nonzero norm,
and then metric (b * 1, 0) (b, 0) = dot b b is nonzero, so L is not total.
-/

open Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℝ OMA.S_mo_94521.V,
      ∀ x : OMA.S_mo_94521.V, x ∈ P ↔ x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0 :=
    ⟨{ carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
       add_mem' := by
         rintro x y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
         show _ ∧ _ ∧ _
         simp [h1, h2, h3, k1, k2, k3]
       zero_mem' := by
         show _ ∧ _ ∧ _
         simp
       smul_mem' := by
         rintro c x ⟨h1, h2, h3⟩
         show _ ∧ _ ∧ _
         simp [h1, h2, h3] }, fun _ => Iff.rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℝ OMA.S_mo_94521.V,
      ∀ x : OMA.S_mo_94521.V, x ∈ L ↔ x.2 = 0 :=
    ⟨{ carrier := {x | x.2 = 0}
       add_mem' := by
         intro x y (h1 : x.2 = 0) (k1 : y.2 = 0)
         show x.2 + y.2 = 0
         rw [h1, k1, add_zero]
       zero_mem' := by
         show _ = _
         simp
       smul_mem' := by
         intro c x (h1 : x.2 = 0)
         show c • x.2 = 0
         rw [h1, smul_zero] }, fun _ => Iff.rfl⟩
  have hIJ : OMA.S_mo_94521.I.imJ = 0 := rfl
  have hIK : OMA.S_mo_94521.I.imK = 0 := rfl
  have hIP : OMA.S_mo_94521.stable OMA.S_mo_94521.I P := by
    intro x hx
    rw [hP] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · show OMA.S_mo_94521.I * x.2 = 0
      rw [h1, mul_zero]
    · show (OMA.S_mo_94521.I * x.1).imJ = 0
      rw [Quaternion.imJ_mul, h2, h3, hIJ, hIK]
      ring
    · show (OMA.S_mo_94521.I * x.1).imK = 0
      rw [Quaternion.imK_mul, h2, h3, hIJ, hIK]
      ring
  have hd0 : OMA.S_mo_94521.dot 0 0 = 0 := by
    simp [OMA.S_mo_94521.dot]
  refine ⟨P, L, hP, hL, hIP, ⟨OMA.S_mo_94521.I, ⟨rfl, ?_⟩, hIP, ?_⟩, ?_, ?_⟩
  · simp [OMA.S_mo_94521.dot, OMA.S_mo_94521.I]
  · intro b hb0 hbI x hx y hy
    rw [hP] at hx hy
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    simp [OMA.S_mo_94521.dot, OMA.S_mo_94521.I] at hbI
    simp [OMA.S_mo_94521.metric, OMA.S_mo_94521.act, OMA.S_mo_94521.dot,
      h1, h2, h3, k1, k2, k3, hb0, hbI]
  · intro x hx
    rw [hL] at hx ⊢
    show OMA.S_mo_94521.I * x.2 = 0
    rw [hx, mul_zero]
  · rintro ⟨a, -, -, hb⟩
    obtain ⟨b, hb0, hab, hbb⟩ : ∃ b : OMA.S_mo_94521.H, b.re = 0 ∧
        OMA.S_mo_94521.dot a b = 0 ∧ OMA.S_mo_94521.dot b b ≠ 0 := by
      by_cases h : a.imI = 0 ∧ a.imJ = 0
      · exact ⟨⟨0, 1, 0, 0⟩, rfl, by simp [OMA.S_mo_94521.dot, h.1],
          by simp [OMA.S_mo_94521.dot]⟩
      · refine ⟨⟨0, a.imJ, -a.imI, 0⟩, rfl, ?_, ?_⟩
        · show a.re * 0 + a.imI * a.imJ + a.imJ * (-a.imI) + a.imK * 0 = 0
          ring
        · show 0 * 0 + a.imJ * a.imJ + (-a.imI) * (-a.imI) + 0 * 0 ≠ 0
          intro h0
          apply h
          constructor
          · exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg a.imI, mul_self_nonneg a.imJ])
          · exact mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg a.imI, mul_self_nonneg a.imJ])
    have := hb b hb0 hab (1, 0) ((hL _).2 rfl) (b, 0) ((hL _).2 rfl)
    simp only [OMA.S_mo_94521.metric, OMA.S_mo_94521.act, mul_one, mul_zero, hd0,
      add_zero] at this
    exact hbb this
