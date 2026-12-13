import OMAStatements.S_mo_433491
import Mathlib

/-!
Symmetry of the inner product gives the double polar inclusion.
Test integrality on the coordinate vectors and sum the converse coordinatewise.
-/

open OMA.S_mo_433491 in
theorem OMA.solution : type_of% @OMA.S_mo_433491.main := by
  intro n
  have anti (A B : AddSubgroup (EuclideanSpace ℝ (Fin n))) (h : A ≤ B) :
      polar B ≤ polar A := fun _ hx y hy => hx y (h hy)
  have dbl (A : AddSubgroup (EuclideanSpace ℝ (Fin n))) : A ≤ polar (polar A) := by
    intro x hx y hy
    rw [real_inner_comm]
    exact hy x hx
  refine ⟨anti, dbl, fun A => le_antisymm (anti _ _ (dbl A)) (dbl _), le_antisymm ?_ ?_⟩
  · intro x hx i
    have h : EuclideanSpace.single i (1 : ℝ) ∈ intLattice n := by
      intro j
      by_cases e : j = i
      · exact ⟨1, by simp [e]⟩
      · exact ⟨0, by simp [e]⟩
    obtain ⟨k, hk⟩ := hx _ h
    exact ⟨k, by simpa [EuclideanSpace.inner_single_right] using hk⟩
  · intro x hx y hy
    change ∀ i, ∃ k : ℤ, x i = (k : ℝ) at hx
    change ∀ i, ∃ k : ℤ, y i = (k : ℝ) at hy
    choose a ha using hx
    choose b hb using hy
    refine ⟨∑ i, a i * b i, ?_⟩
    rw [PiLp.inner_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, hb, Int.cast_mul, Real.inner_apply, mul_comm]
