import OMAStatements.S_mo_429481
import Mathlib

/-!
The entries of the frame are polynomials, hence smooth. On the sphere each column is
tangent (direct computation). Writing F for the frame and D = 1 + z^2, one has
F^T F = D * I and F F^T = D * (projection onto the tangent pair) on the sphere, so
v = D⁻¹ F^T w is the unique preimage of a tangent pair w.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_429481.frame] <;> fun_prop
  · intro x hs
    have k0 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 0 =
        (1 - x 0 * x 0) * v 0 + x 0 * x 1 * v 1 - x 2 * v 3 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    have k1 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 1 =
        -(x 0 * x 1) * v 0 + (x 1 * x 1 - 1) * v 1 + x 2 * v 2 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    have k2 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 2 =
        -(x 0 * x 2) * v 0 + x 1 * x 2 * v 1 - x 1 * v 2 + x 0 * v 3 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    have k3 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 3 =
        -(x 0 * x 1) * v 0 + (1 - x 0 * x 0) * v 1 + x 2 * v 2 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    have k4 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 4 =
        (1 - x 1 * x 1) * v 0 - x 0 * x 1 * v 1 + x 2 * v 3 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    have k5 : ∀ v : Fin 4 → ℝ, (OMA.S_mo_429481.frame x *ᵥ v) 5 =
        -(x 1 * x 2) * v 0 - x 0 * x 2 * v 1 - x 0 * v 2 - x 1 * v 3 := by
      intro v
      simp only [OMA.S_mo_429481.frame, mulVec, dotProduct, Fin.sum_univ_four, of_apply, cons_val]
      ring
    refine ⟨fun v => ?_, fun w hw => ?_⟩
    · show _ ∧ _
      rw [k0, k1, k2, k3, k4, k5]
      constructor
      · linear_combination (-(x 0) * v 0 + x 1 * v 1) * hs
      · linear_combination (-(x 1) * v 0 - x 0 * v 1) * hs
    · obtain ⟨h1, h2⟩ := hw
      have hD : (1 + x 2 ^ 2 : ℝ) ≠ 0 := by positivity
      obtain ⟨E, hE⟩ : ∃ E : ℝ, (1 + x 2 ^ 2) * E = 1 := ⟨_, mul_inv_cancel₀ hD⟩
      let v0 : Fin 4 → ℝ :=
        ![E * ((1 - x 0 ^ 2) * w 0 - x 0 * x 1 * w 1 - x 0 * x 2 * w 2 - x 0 * x 1 * w 3
            + (1 - x 1 ^ 2) * w 4 - x 1 * x 2 * w 5),
          E * (x 0 * x 1 * w 0 + (x 1 ^ 2 - 1) * w 1 + x 1 * x 2 * w 2 + (1 - x 0 ^ 2) * w 3
            - x 0 * x 1 * w 4 - x 0 * x 2 * w 5),
          E * (x 2 * w 1 - x 1 * w 2 + x 2 * w 3 - x 0 * w 5),
          E * (-(x 2 * w 0) + x 0 * w 2 + x 2 * w 4 - x 1 * w 5)]
      have q0 : v0 0 = E * ((1 - x 0 ^ 2) * w 0 - x 0 * x 1 * w 1 - x 0 * x 2 * w 2
          - x 0 * x 1 * w 3 + (1 - x 1 ^ 2) * w 4 - x 1 * x 2 * w 5) := rfl
      have q1 : v0 1 = E * (x 0 * x 1 * w 0 + (x 1 ^ 2 - 1) * w 1 + x 1 * x 2 * w 2
          + (1 - x 0 ^ 2) * w 3 - x 0 * x 1 * w 4 - x 0 * x 2 * w 5) := rfl
      have q2 : v0 2 = E * (x 2 * w 1 - x 1 * w 2 + x 2 * w 3 - x 0 * w 5) := rfl
      have q3 : v0 3 = E * (-(x 2 * w 0) + x 0 * w 2 + x 2 * w 4 - x 1 * w 5) := rfl
      refine ⟨v0, ?_, fun v hv => ?_⟩
      · have e0 : (OMA.S_mo_429481.frame x *ᵥ v0) 0 = w 0 := by
          rw [k0, q0, q1, q3]
          linear_combination E * ((x 0 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 0) * h1 - w 4 * hs) + w 0 * hE
        have e1 : (OMA.S_mo_429481.frame x *ᵥ v0) 1 = w 1 := by
          rw [k1, q0, q1, q2]
          linear_combination E * ((x 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 1) * h1 + w 3 * hs) + w 1 * hE
        have e2 : (OMA.S_mo_429481.frame x *ᵥ v0) 2 = w 2 := by
          rw [k2, q0, q1, q2, q3]
          linear_combination E * ((x 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 2) * h1 + w 2 * hs) + w 2 * hE
        have e3 : (OMA.S_mo_429481.frame x *ᵥ v0) 3 = w 3 := by
          rw [k3, q0, q1, q2]
          linear_combination E * ((x 0 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 0) * h2 + w 1 * hs) + w 3 * hE
        have e4 : (OMA.S_mo_429481.frame x *ᵥ v0) 4 = w 4 := by
          rw [k4, q0, q1, q3]
          linear_combination E * ((x 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 1) * h2 - w 0 * hs) + w 4 * hE
        have e5 : (OMA.S_mo_429481.frame x *ᵥ v0) 5 = w 5 := by
          rw [k5, q0, q1, q2, q3]
          linear_combination E * ((x 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)
            - (1 + x 2 ^ 2) * x 2) * h2 + w 5 * hs) + w 5 * hE
        ext i
        fin_cases i
        exacts [e0, e1, e2, e3, e4, e5]
      · have h0' := congrFun hv 0
        have h1' := congrFun hv 1
        have h2' := congrFun hv 2
        have h3' := congrFun hv 3
        have h4' := congrFun hv 4
        have h5' := congrFun hv 5
        rw [k0] at h0'
        rw [k1] at h1'
        rw [k2] at h2'
        rw [k3] at h3'
        rw [k4] at h4'
        rw [k5] at h5'
        ext j
        fin_cases j
        · show v 0 = v0 0
          rw [q0]
          linear_combination E * ((1 - x 0 ^ 2) * h0' - x 0 * x 1 * h1' - x 0 * x 2 * h2'
            - x 0 * x 1 * h3' + (1 - x 1 ^ 2) * h4' - x 1 * x 2 * h5'
            - (x 0 ^ 2 + x 1 ^ 2 - 1) * v 0 * hs) - v 0 * hE
        · show v 1 = v0 1
          rw [q1]
          linear_combination E * (x 0 * x 1 * h0' + (x 1 ^ 2 - 1) * h1' + x 1 * x 2 * h2'
            + (1 - x 0 ^ 2) * h3' - x 0 * x 1 * h4' - x 0 * x 2 * h5'
            - (x 0 ^ 2 + x 1 ^ 2 - 1) * v 1 * hs) - v 1 * hE
        · show v 2 = v0 2
          rw [q2]
          linear_combination E * (x 2 * h1' - x 1 * h2' + x 2 * h3' - x 0 * h5'
            - v 2 * hs) - v 2 * hE
        · show v 3 = v0 3
          rw [q3]
          linear_combination E * (-(x 2 * h0') + x 0 * h2' + x 2 * h4' - x 1 * h5'
            - v 3 * hs) - v 3 * hE
