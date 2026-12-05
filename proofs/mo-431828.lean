import OMAStatements.S_mo_431828
import Mathlib

/-!
The derivative comes from the quotient rule applied to κ / (1 + s κ).
For the bound, clear denominators: it reduces to 1 + t κ ≤ κ t + κ / ε, i.e. ε ≤ κ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκ0 : 0 < κ := lt_of_lt_of_le hε hκ
  have hpos : 0 < 1 + t * κ := by
    have := mul_nonneg ht hκ0.le
    linarith
  refine ⟨?_, ?_⟩
  · have hd : HasDerivAt (fun s => κ / (1 + s * κ))
        ((0 * (1 + t * κ) - κ * (1 * κ)) / (1 + t * κ) ^ 2) t :=
      (hasDerivAt_const t κ).div (((hasDerivAt_id' t).mul_const κ).const_add 1) hpos.ne'
    show HasDerivAt (fun s => κ / (1 + s * κ)) _ t
    refine hd.congr_deriv ?_
    rw [OMA.S_mo_431828.parallel, div_pow]
    ring
  · have h1 : 0 < t + 1 / ε := by
      have := one_div_pos.2 hε
      linarith
    have h2 : 1 ≤ κ * (1 / ε) := by
      rw [mul_one_div]
      exact (one_le_div hε).2 hκ
    rw [OMA.S_mo_431828.parallel, inv_eq_one_div, div_le_div_iff₀ h1 hpos]
    linarith
