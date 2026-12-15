import OMAStatements.S_mo_268524
import Mathlib

/-!
Take the two rulings. Each subsheaf has a nonpositive coordinate,
whereas either summand already has the slope of the whole bundle.
-/

open OMA.S_mo_268524 in
theorem OMA.solution : type_of% @OMA.S_mo_268524.main := by
  have pos : ∀ d, hasSection d → (0 : Bidegree) ≤ d := by
    rintro d ⟨p, hp, hw⟩
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
    rw [← hw (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_nonneg
    intro i _
    apply nsmul_nonneg
    cases i <;> constructor <;> norm_num [weight]
  refine ⟨(1, 0), (0, 1), ?_, ?_⟩
  · intro D h n hn hs
    have H := pos _ hs
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases h with h | h
    · have h₁ := (pos _ h).2
      have h₂ := H.2
      simp [nsmul_eq_mul] at h₁ h₂
      nlinarith
    · have h₁ := (pos _ h).1
      have h₂ := H.1
      simp [nsmul_eq_mul] at h₁ h₂
      nlinarith
  · intro h
    have hs : hasSection ((1, 0) - (1, 0)) := by
      rw [sub_self]
      exact ⟨1, one_ne_zero, MvPolynomial.isWeightedHomogeneous_one ℂ weight⟩
    have H := h (1, 0) (Or.inl hs)
    norm_num [degree] at H
