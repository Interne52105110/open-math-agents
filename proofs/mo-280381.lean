import OMAStatements.S_mo_280381
import Mathlib

/-!
The statement is false as formalised. Take n = 1, a = 0, b = 1: the monomial (0, 0, 1, 0) lies in
Mon 1 0 1 and 0 < 1. For every m, an element e of Mon 1 (m*0) (m*1) has e.1 = e.2.1 = e.2.2.2 = 0 and
e.2.2.1 = m, so the type is a single point and the space of sections has finrank at most 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280381.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 0 1 ⟨⟨(0, 0, 1, 0), by simp⟩⟩ Nat.one_pos
  let e0 : OMA.S_mo_280381.Mon 1 (m * 0) (m * 1) := ⟨(0, 0, m, 0), by simp⟩
  have hs : ∀ e : OMA.S_mo_280381.Mon 1 (m * 0) (m * 1), e = e0 := by
    rintro ⟨⟨a, b, c, d⟩, h1, h2⟩
    dsimp only at h1 h2
    have hv : a = 0 ∧ b = 0 ∧ c = m ∧ d = 0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    rfl
  have hle : Module.finrank ℂ (OMA.S_mo_280381.Sections 1 (m * 0) (m * 1)) ≤ 1 := by
    apply finrank_le_one (Finsupp.single e0 1)
    intro w
    refine ⟨w e0, ?_⟩
    ext e
    rw [hs e]
    simp
  omega
