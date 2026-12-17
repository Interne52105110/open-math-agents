import OMAStatements.S_mo_218156
import Mathlib

/-!
SAT reduces to itself by the identity. Its empty formula cannot be in the
image of a strictly length-increasing sampler.
-/

open OMA.S_mo_218156 in
theorem OMA.solution : type_of% @OMA.S_mo_218156.main := by
  rintro ⟨W, _, hw⟩
  have hc : NPComplete cnfSAT :=
    ⟨⟨id, ⟨Turing.idComputableInPolyTime id⟩, fun _ => Iff.rfl⟩, fun _ h => h⟩
  obtain ⟨f, ⟨_, _, he⟩, _, hl⟩ := hw cnfSAT hc
  have hm : [] ∈ cnfSAT := ⟨[], rfl, fun _ => false, by simp⟩
  rw [← he] at hm
  obtain ⟨w, hw', h⟩ := hm
  have hh := hl w hw'
  rw [h] at hh
  exact False.elim (Nat.not_lt_zero _ hh)
