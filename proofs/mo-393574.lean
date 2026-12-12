import OMAStatements.S_mo_393574
import Mathlib

/-!
Apply the geometric sum identity, then evaluate the power at minus one by parity.
-/

open OMA.S_mo_393574 in
theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  have h : ∀ q : ℤ, (q - 1) * projPoly n q = q ^ (n + 1) - 1 :=
    fun q => mul_geom_sum q (n + 1)
  refine ⟨h, by simp [projPoly], ?_⟩
  have e := h (-1)
  rw [pow_succ] at e
  rcases Nat.even_or_odd n with hn | hn
  · rw [if_pos hn]
    rw [hn.neg_one_pow] at e
    linarith
  · rw [if_neg (Nat.not_even_iff_odd.mpr hn)]
    rw [hn.neg_one_pow] at e
    linarith
