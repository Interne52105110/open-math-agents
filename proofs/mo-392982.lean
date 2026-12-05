import OMAStatements.S_mo_392982
import Mathlib

/-!
Markov's inequality bounds the mass of `{r ^ 2 ≤ distortion}` by `ε / r ^ 2`. On the complement,
some centre of `S` lies within distance `r`, so that complement is covered by the `S.card` caps,
each of mass at most `p`. Hence `1 - ε / r ^ 2 ≤ S.card * p`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_392982.main := by
  intro d μ _ S hS ε r p hε hr hεr hp hint hle hcap
  have hmem : ∀ x, ∃ y ∈ S, OMA.S_mo_392982.distortion S hS x = dist x y ^ 2 := by
    intro x
    obtain ⟨y, hy, hxy⟩ :=
      Finset.mem_image.1 (Finset.min'_mem (S.image fun y => dist x y ^ 2) (hS.image _))
    exact ⟨y, hy, hxy.symm⟩
  have hnn : ∀ x, 0 ≤ OMA.S_mo_392982.distortion S hS x := by
    intro x
    obtain ⟨y, -, hxy⟩ := hmem x
    rw [hxy]
    positivity
  have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hint (r ^ 2)
  have hA : μ.real {x | r ^ 2 ≤ OMA.S_mo_392982.distortion S hS x} ≤ ε / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hU : 1 ≤ μ.real {x | r ^ 2 ≤ OMA.S_mo_392982.distortion S hS x} +
      μ.real {x | OMA.S_mo_392982.distortion S hS x < r ^ 2} :=
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real ({x | r ^ 2 ≤ OMA.S_mo_392982.distortion S hS x} ∪
          {x | OMA.S_mo_392982.distortion S hS x < r ^ 2}) :=
        measureReal_mono fun x _ => le_or_gt (r ^ 2) (OMA.S_mo_392982.distortion S hS x)
      _ ≤ _ := measureReal_union_le _ _
  have hB : μ.real {x | OMA.S_mo_392982.distortion S hS x < r ^ 2} ≤ S.card * p :=
    calc μ.real {x | OMA.S_mo_392982.distortion S hS x < r ^ 2}
        ≤ μ.real (⋃ y ∈ S, {x | dist x y ≤ r}) := by
          refine measureReal_mono (fun x hx => ?_) (measure_ne_top μ _)
          have hx' : OMA.S_mo_392982.distortion S hS x < r ^ 2 := hx
          obtain ⟨y, hy, hxy⟩ := hmem x
          rw [hxy] at hx'
          have hd : dist x y ≤ r := by nlinarith [dist_nonneg (x := x) (y := y)]
          exact Set.mem_iUnion₂.2 ⟨y, hy, hd⟩
      _ ≤ ∑ y ∈ S, μ.real {x | dist x y ≤ r} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ S, p := Finset.sum_le_sum hcap
      _ = S.card * p := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hp]
  linarith
