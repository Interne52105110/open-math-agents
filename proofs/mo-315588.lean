import OMAStatements.S_mo_315588
import Mathlib

/-!
The first minor and a cubic suffice. Modulo the first minor, the squares
of the other minors are coordinate multiples of the cubic.
-/

open OMA.S_mo_315588 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315588.main) := by
  intro h
  apply h
  have e (p : Fin 4 → ℂ) (i : Fin 4) : AnalyticAt ℂ (fun x : Fin 4 → ℂ => x i) p :=
    (ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt p
  refine ⟨Set.univ, Filter.univ_mem, fun p => p 0 * p 2 - p 1 ^ 2,
    fun p => p 0 * p 3 ^ 2 - 2 * p 1 * p 2 * p 3 + p 2 ^ 3, ?_, ?_, ?_⟩
  · intro p _
    exact ((e p 0).mul (e p 2)).sub ((e p 1).pow 2)
  · intro p _
    have c : AnalyticAt ℂ (fun _ : Fin 4 → ℂ => (2 : ℂ)) p := analyticAt_const
    exact (((e p 0).mul ((e p 3).pow 2)).sub
      (((c.mul (e p 1)).mul (e p 2)).mul (e p 3))).add ((e p 2).pow 3)
  intro p _
  change (_ = 0 ∧ _ = 0 ∧ _ = 0) ↔ _
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, ?_⟩
    linear_combination p 3 * b - p 2 * c
  · rintro ⟨a, g⟩
    refine ⟨a, ?_, ?_⟩
    · apply sq_eq_zero_iff.mp
      linear_combination p 0 * g - p 2 ^ 2 * a
    · apply sq_eq_zero_iff.mp
      linear_combination p 2 * g - p 3 ^ 2 * a
