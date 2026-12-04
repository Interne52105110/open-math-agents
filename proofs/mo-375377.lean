import OMAStatements.S_mo_375377
import Mathlib

/-!
Finite-dimensional spaces are reflexive, so the evaluation map is bijective. For
V = ℕ →₀ ℂ of countable dimension, Erdős–Kaplansky gives rank V < rank V* < rank V**,
while a surjective evaluation map would force rank V** ≤ rank V.
-/

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  refine ⟨fun V _ _ _ => (Module.bijective_dual_eval ℂ V).2, ?_⟩
  intro hs
  have h0 : Cardinal.aleph0 ≤ Module.rank ℂ (ℕ →₀ ℂ) := by
    rw [rank_finsupp_self', Cardinal.mk_nat]
  have h1 := rank_lt_rank_dual h0
  have h2 := rank_lt_rank_dual (h0.trans h1.le)
  have h3 := LinearMap.rank_le_of_surjective _ hs
  exact absurd (h1.trans h2) (not_lt.2 h3)
