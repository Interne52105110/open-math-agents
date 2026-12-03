import OMAStatements.S_arxiv_1909_11247
import Mathlib

/-!
From the quadratic relation and centrality of c one gets s y = x s + c y and y s = s x + c y.
The first commutation follows by adding; the second by expressing s x and x s through these
identities and using that x and y commute.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247.main := by
  intro R _ σ x y c hcentral hquad hadj hxy
  have hc : ∀ z : R, c * z = z * c := fun z => (hcentral z).eq
  have h1 : σ * y = x * σ + c * y := by
    have e : σ * (σ * x * σ) = (σ * σ) * x * σ := by noncomm_ring
    rw [hadj, e, hquad]
    noncomm_ring
  have h2 : y * σ = σ * x + c * y := by
    have e : σ * x * σ * σ = σ * x + σ * x * c * σ := by
      rw [mul_assoc (σ * x) σ σ, hquad]
      noncomm_ring
    rw [hadj, e, ← hc (σ * x)]
    noncomm_ring
  have hA : σ * x = y * σ - c * y := eq_sub_of_add_eq h2.symm
  have hB : x * σ = σ * y - c * y := eq_sub_of_add_eq h1.symm
  refine ⟨?_, ?_⟩
  · show σ * (x + y) = (x + y) * σ
    rw [mul_add, add_mul, h1, h2]
    abel
  · show σ * (x * y) = x * y * σ
    have e1 : σ * (x * y) = y * σ * y - c * y * y := by
      rw [← mul_assoc, hA]
      noncomm_ring
    have e2 : x * y * σ = y * σ * y - c * y * y := by
      rw [hxy.eq, mul_assoc y x σ, hB, mul_sub, ← mul_assoc y c y, ← hc y]
      noncomm_ring
    rw [e1, e2]
