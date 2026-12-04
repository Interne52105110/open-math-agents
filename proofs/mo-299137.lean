import OMAStatements.S_mo_299137
import Mathlib

/-!
The inclusion `I → ℝ` is a continuous map whose values at the two endpoints differ by `1`, so `1`
is a boundary. Hence the quotient map sends `1` and `0` to the same class and is not injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299137.main := by
  intro h
  have h1 : (1 : ℝ) ∈ OMA.S_mo_299137.boundaries := by
    apply Submodule.subset_span
    refine ⟨⟨fun x => (x : ℝ), continuous_subtype_val⟩, ?_⟩
    show ((1 : ℝ) - 0) = 1
    norm_num
  have h2 : OMA.S_mo_299137.boundaries.mkQ 1 = OMA.S_mo_299137.boundaries.mkQ 0 := by
    rw [map_zero, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h1
  exact one_ne_zero (h h2)
