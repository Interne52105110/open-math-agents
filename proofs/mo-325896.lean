import OMAStatements.S_mo_325896
import Mathlib

/-!
Evaluating the outer variable at `-(X ^ p)` gives a `k`-algebra map `φ : k[X][X] → k[X]` killing
the relation, hence a map `ψ` from the quotient. The inverse `χ : k[X] → quotient` sends `X` to
the class of `C X`. Both composites are the identity: on `k[X]` it suffices to check `X`, and on
the quotient it suffices to check the classes of `C X` and of `X`; the latter uses that the
class of `X` equals `-(class of C X) ^ p` because the relation lies in `J`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ _ p _ _ relation J
  let φ : Polynomial (Polynomial k) →ₐ[k] Polynomial k :=
    (Polynomial.aeval (R := Polynomial k) (-(X ^ p) : Polynomial k)).restrictScalars k
  have hφC : φ (C X) = X := by simp [φ]
  have hφX : φ X = -(X ^ p) := by simp [φ]
  have hJ : ∀ a ∈ J, φ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hr : φ relation = 0 := by simp [φ, relation]
    rw [map_mul, hr, zero_mul]
  let ψ := Ideal.Quotient.liftₐ J φ hJ
  have hψ : ∀ a, ψ (Ideal.Quotient.mk J a) = φ a := fun a => rfl
  let χ : Polynomial k →ₐ[k] (Polynomial (Polynomial k) ⧸ J) :=
    Polynomial.aeval (Ideal.Quotient.mk J (C X))
  have hχX : χ X = Ideal.Quotient.mk J (C X) := Polynomial.aeval_X _
  have hrel0 : Ideal.Quotient.mk J (C (X ^ p)) + Ideal.Quotient.mk J X = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h1 : ψ.comp χ = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    show ψ (χ X) = X
    rw [hχX, hψ, hφC]
  have h2 : χ.comp ψ = AlgHom.id k _ := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      show χ (ψ (Ideal.Quotient.mk J (C X))) = Ideal.Quotient.mk J (C X)
      rw [hψ, hφC, hχX]
    · show χ (ψ (Ideal.Quotient.mk J X)) = Ideal.Quotient.mk J X
      rw [hψ, hφX, map_neg, map_pow, hχX, ← map_pow, ← Polynomial.C_pow]
      linear_combination -hrel0
  refine ⟨AlgEquiv.ofAlgHom ψ χ h1 h2, ?_, ?_⟩
  · show ψ (Ideal.Quotient.mk J (C X)) = X
    rw [hψ, hφC]
  · show ψ (Ideal.Quotient.mk J X) = -(X ^ p)
    rw [hψ, hφX]
