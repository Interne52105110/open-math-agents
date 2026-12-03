import OMAStatements.S_mo_352518
import Mathlib

/-!
Linear polynomials are irreducible. A quadratic `X ^ 2 + C c` with a root is not irreducible
(an irreducible polynomial with a root has degree one). Over the reals it has a root exactly
when `c ≤ 0`; for `c > 0` it is monic of degree two without roots, hence irreducible. Over the
complex numbers it always has a root (fundamental theorem of algebra).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  have hroot : ∀ (K : Type) [Field K] (c x : K), x ^ 2 + c = 0 →
      ¬ Irreducible (X ^ 2 + C c : Polynomial K) := by
    intro K _ c x hx hirr
    have h1 := degree_eq_one_of_irreducible_of_root hirr (x := x)
      (show eval x (X ^ 2 + C c) = 0 by simp [hx])
    have h2 : (X ^ 2 + C c : Polynomial K).natDegree = 1 := natDegree_eq_of_degree_eq_some h1
    rw [natDegree_X_pow_add_C] at h2
    omega
  refine ⟨fun c => irreducible_of_degree_eq_one (degree_X_add_C c), fun c => ⟨?_, ?_⟩,
    fun c => irreducible_of_degree_eq_one (degree_X_add_C c), fun c => ?_⟩
  · intro h
    by_contra hc
    rw [not_lt] at hc
    exact hroot ℝ c (Real.sqrt (-c)) (by rw [Real.sq_sqrt (by linarith)]; ring) h
  · intro hc
    rw [Monic.irreducible_iff_roots_eq_zero_of_degree_le_three (monic_X_pow_add_C c two_ne_zero)
      (by rw [natDegree_X_pow_add_C]) (by rw [natDegree_X_pow_add_C]; norm_num)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have h2 : eval x (X ^ 2 + C c) = 0 := isRoot_of_mem_roots hx
    simp at h2
    nlinarith [sq_nonneg x]
  · have hd : 0 < degree (X ^ 2 + C c : Polynomial ℂ) :=
      natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_pow_add_C]; norm_num)
    obtain ⟨z, hz⟩ := Complex.exists_root hd
    have hz' : eval z (X ^ 2 + C c) = 0 := hz
    simp at hz'
    exact hroot ℂ c z hz'
