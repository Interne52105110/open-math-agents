import OMAStatements.S_mo_136266
import Mathlib

/-!
Each coordinate idempotent acts by zero on the quotient. A section must therefore vanish in every coordinate, although the constant one has infinite support.
-/

open OMA.S_mo_136266 in
theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  constructor
  · intro K V _ _ _
    infer_instance
  intro K _
  constructor
  · intro f
    refine ⟨fun i => (f i)⁻¹, ?_⟩
    funext i
    change f i * (f i)⁻¹ * f i = f i
    by_cases h : f i = 0
    · simp [h]
    rw [mul_inv_cancel₀ h, one_mul]
  rintro ⟨s, hs⟩
  let I := finSuppIdeal K
  let q := I.mkQ
  have hz : s (q 1) = 0 := by
    funext i
    let e : ℕ → K := Pi.single i 1
    have he : e ∈ I := by
      change (Function.support e).Finite
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hji
      exact hj (Pi.single_eq_of_ne (show j ≠ i from hji) _)
    have hq : q e = 0 := (Submodule.Quotient.mk_eq_zero I).mpr he
    have ha : e • s (q 1) = 0 := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, hq, map_zero]
    simpa [e] using congrFun ha i
  have h : q (s (q 1)) = q 1 := LinearMap.congr_fun hs (q 1)
  rw [hz, map_zero] at h
  have hfin : (Function.support (1 : ℕ → K)).Finite :=
    (Submodule.Quotient.mk_eq_zero I).mp h.symm
  exact Set.infinite_univ (by simpa using hfin : (Set.univ : Set ℕ).Finite)
