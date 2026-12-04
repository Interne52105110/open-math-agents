import OMAStatements.S_mo_487472
import Mathlib

/-!
Key fact: x0 lies in S exactly when every index i with x0 = -c i has c i ^ 2 = d.
Indeed the i-th equation reads x i * (x0 + c i) = c i * x0 + d, solvable by division when
x0 + c i is nonzero, and equivalent to c i ^ 2 = d when x0 = -c i. Hence R is always contained
in S, and S = R holds iff every y outside R fails the criterion, which is the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  intro p _ d n c
  have key : ∀ x0 : ZMod p, x0 ∈ OMA.S_mo_487472.S p d n c ↔ ∀ i, x0 = -c i → c i ^ 2 = d := by
    intro x0
    constructor
    · rintro ⟨x, hx⟩ i hi
      have h := hx i
      rw [hi] at h
      linear_combination h
    · intro h
      refine ⟨fun i => if x0 + c i = 0 then 0 else (c i * x0 + d) / (x0 + c i), fun i => ?_⟩
      by_cases h0 : x0 + c i = 0
      · have hxe : x0 = -c i := eq_neg_of_add_eq_zero_left h0
        have hc := h i hxe
        simp only [if_pos h0]
        linear_combination (-c i) * hxe + hc
      · simp only [if_neg h0]
        linear_combination div_mul_cancel₀ (c i * x0 + d) h0
  have hRS : OMA.S_mo_487472.R p d ⊆ OMA.S_mo_487472.S p d n c := by
    intro y hy
    rw [key]
    intro i hi
    have hy' : y ^ 2 = d := hy
    rw [← hy', hi]
    ring
  constructor
  · intro h y hy
    rw [← h, key, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    rw [Classical.not_imp] at hi
    exact ⟨i, hi.1, hi.2⟩
  · intro h
    refine Set.Subset.antisymm (fun y hy => ?_) hRS
    by_contra hyR
    obtain ⟨i, hi, hc⟩ := h y hyR
    exact hc ((key y).1 hy i hi)
