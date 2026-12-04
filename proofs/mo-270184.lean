import OMAStatements.S_mo_270184
import Mathlib

/-!
(1) With α = wedge p2 p0 and β = wedge p2 p1, the matrix sending v to
(α * wedge v p1, β * wedge v p0) maps p to the standard triple; its determinant is
α * β * wedge p1 p0. (2)-(4) are direct computations. (5) The conditions force
b = c = 0 and d = -a, so the determinant is -a^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, h2⟩ := hp
    obtain ⟨α, hα⟩ : ∃ α, α = OMA.S_mo_270184.wedge (p 2) (p 0) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = OMA.S_mo_270184.wedge (p 2) (p 1) := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := hα ▸ h2 2 0 (by decide)
    have hβ0 : β ≠ 0 := hβ ▸ h2 2 1 (by decide)
    have h10 := h2 1 0 (by decide)
    refine ⟨α * (p 1).2, -(α * (p 1).1), β * (p 0).2, -(β * (p 0).1), ?_, ?_⟩
    · have e : α * (p 1).2 * -(β * (p 0).1) - -(α * (p 1).1) * (β * (p 0).2)
          = α * β * OMA.S_mo_270184.wedge (p 1) (p 0) := by
        unfold OMA.S_mo_270184.wedge
        ring
      rw [e]
      exact mul_ne_zero (mul_ne_zero hα0 hβ0) h10
    · subst hα hβ
      intro i
      fin_cases i
      · show OMA.S_mo_270184.wedge (_ * (p 0).1 + _ * (p 0).2, _ * (p 0).1 + _ * (p 0).2)
          ((1 : ℂ), (0 : ℂ)) = 0
        simp only [OMA.S_mo_270184.wedge]
        ring
      · show OMA.S_mo_270184.wedge (_ * (p 1).1 + _ * (p 1).2, _ * (p 1).1 + _ * (p 1).2)
          ((0 : ℂ), (1 : ℂ)) = 0
        simp only [OMA.S_mo_270184.wedge]
        ring
      · show OMA.S_mo_270184.wedge (_ * (p 2).1 + _ * (p 2).2, _ * (p 2).1 + _ * (p 2).2)
          ((1 : ℂ), (1 : ℂ)) = 0
        simp only [OMA.S_mo_270184.wedge]
        ring
  · refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [OMA.S_mo_270184.standard]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.standard] at hij ⊢
  · refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [OMA.S_mo_270184.standard]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.standard] at hij ⊢
  · refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [OMA.S_mo_270184.reversed]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.reversed] at hij ⊢
  · rintro ⟨a, b, c, d, hdet, h⟩
    have hc : c = 0 := by
      have h0 := h 0
      simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.standard,
        OMA.S_mo_270184.reversed] at h0
      linarith
    have hb : b = 0 := by
      have h1 := h 1
      simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.standard,
        OMA.S_mo_270184.reversed] at h1
      linarith
    have hs : a + b + c + d = 0 := by
      have h2 := h 2
      simp [OMA.S_mo_270184.wedge, OMA.S_mo_270184.standard,
        OMA.S_mo_270184.reversed] at h2
      linarith
    have hd : d = -a := by linarith
    rw [hb, hc, hd] at hdet
    nlinarith [sq_nonneg a]
