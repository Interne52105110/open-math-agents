import OMAStatements.S_mo_295303
import Mathlib

/-!
A complementary ideal would be annihilated by the nonzero prime p, hence zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p _
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  let I := Ideal.span {(p : ℤ_[p])}
  have no : ¬ ∃ K : Ideal ℤ_[p], IsCompl I K := by
    rintro ⟨K, h⟩
    have hk : K = ⊥ := by
      apply bot_unique
      intro x hx
      have hm : (p : ℤ_[p]) * x ∈ I ⊓ K :=
        ⟨I.mul_mem_right x (Ideal.subset_span (Set.mem_singleton _)), K.mul_mem_left _ hx⟩
      rw [h.inf_eq_bot] at hm
      exact (mul_eq_zero.mp (show (p : ℤ_[p]) * x = 0 from hm)).resolve_left hp.ne_zero
    have ht := h.sup_eq_top
    rw [hk, sup_bot_eq] at ht
    exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp ht)
  exact ⟨no, fun _ => no (exists_isCompl I)⟩
