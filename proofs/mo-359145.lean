import OMAStatements.S_mo_359145
import Mathlib

/-!
The span W of the finite set C is finite-dimensional, so W is not the whole (infinite-dimensional)
space and its orthogonal complement contains a unit vector f. For c in C, f is orthogonal to c,
so the squared distance from f to c is 1 + the squared norm of c, at least 1, hence above ε.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  intro X H _ _ _ eval _ hH ε _ hε1 C
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (C : Set H)) :=
    FiniteDimensional.span_of_finite ℝ C.finite_toSet
  have hne : (Submodule.span ℝ (C : Set H))ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    apply hH
    apply Module.finite_def.2
    rw [← h]
    exact Submodule.fg_span C.finite_toSet
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
  · intro c hc
    have hf : ‖v‖⁻¹ • v ∈ (Submodule.span ℝ (C : Set H))ᗮ := Submodule.smul_mem _ _ hv
    have h1 : inner ℝ c (‖v‖⁻¹ • v) = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf c (Submodule.subset_span hc)
    have h2 : inner ℝ (‖v‖⁻¹ • v) c = 0 := by rw [real_inner_comm]; exact h1
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
    have hsq := norm_sub_sq_real (‖v‖⁻¹ • v) c
    rw [h2, hn] at hsq
    rw [dist_eq_norm]
    by_contra hle
    rw [not_lt] at hle
    nlinarith [norm_nonneg (‖v‖⁻¹ • v - c), norm_nonneg c]
