import OMAStatements.S_mo_151260
import Mathlib

/-!
Take the centralizer of one of two noncommuting elements.
It contains that element and excludes the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  intro G _ h
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨y, hy⟩ := not_forall.mp hx
  refine ⟨Subgroup.centralizer {x}, ?_, ?_⟩
  · intro he
    have hm : x ∈ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
    rw [he, Subgroup.mem_bot] at hm
    exact hy (by rw [hm, one_mul, mul_one])
  · intro he
    have hm : y ∈ Subgroup.centralizer ({x} : Set G) := by simp [he]
    exact hy (Subgroup.mem_centralizer_iff.mp hm x rfl)
