import OMAStatements.S_mo_412382
import Mathlib

/-!
Write `d = a 0 * b 1 - a 1 * b 0` and `e₀, e₁` for the standard basis.
Expanding in the basis, `ι a * ι b = d • (ι e₀ * ι e₁)` (squares vanish, `ι` anticommutes),
and `ι e₀ * ι e₁ ≠ 0` because `liftAlternating` of the determinant sends it to `1`.
So the wedge is nonzero iff `d ≠ 0`. For the span: if `d ≠ 0`, Cramer's rule writes every
vector in terms of `a, b`; if `e₀, e₁` are in the span, the coefficient matrix has a
determinant `c` with `d * c = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412382.main := by
  intro K _ a b
  have hsq0 := ExteriorAlgebra.ι_sq_zero (R := K) (Pi.single 0 1 : Fin 2 → K)
  have hsq1 := ExteriorAlgebra.ι_sq_zero (R := K) (Pi.single 1 1 : Fin 2 → K)
  have hanti : ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K) *
      ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K) =
      -(ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K) *
        ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have ha : a = a 0 • (Pi.single 0 1 : Fin 2 → K) + a 1 • (Pi.single 1 1 : Fin 2 → K) := by
    funext i
    fin_cases i <;> simp
  have hb : b = b 0 • (Pi.single 0 1 : Fin 2 → K) + b 1 • (Pi.single 1 1 : Fin 2 → K) := by
    funext i
    fin_cases i <;> simp
  have hA : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b =
      (a 0 * b 1 - a 1 * b 0) • (ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K) *
        ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K)) := by
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq0, hsq1,
      hanti]
    module
  have hB : ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K) *
      ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K) ≠ 0 := by
    intro h0
    let f : ∀ i, (Fin 2 → K) [⋀^Fin i]→ₗ[K] K := fun i =>
      match i with
      | 2 => Matrix.detRowAlternating
      | _ => 0
    have h1 : ExteriorAlgebra.liftAlternating f (ExteriorAlgebra.ιMulti K 2
        (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → K)) =
        f 2 (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → K) :=
      ExteriorAlgebra.liftAlternating_apply_ιMulti f _
    have h2 : ExteriorAlgebra.ιMulti K 2 (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → K) =
        ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K) *
          ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K) := by
      rw [ExteriorAlgebra.ιMulti_apply]
      simp
    have h3 : f 2 (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → K) = 1 := by
      show Matrix.det (Matrix.of (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → K)) = 1
      rw [Matrix.det_fin_two]
      simp
    rw [h2, h0, map_zero, h3] at h1
    exact zero_ne_one h1
  have hprod : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0 ↔
      a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    rw [hA]
    exact ⟨fun h hd => h (by rw [hd, zero_smul]), fun hd => smul_ne_zero hd hB⟩
  have hspan : Submodule.span K ({a, b} : Set (Fin 2 → K)) = ⊤ ↔
      a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    constructor
    · intro hs hd
      have he0 : (Pi.single 0 1 : Fin 2 → K) ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := by
        rw [hs]
        exact Submodule.mem_top
      have he1 : (Pi.single 1 1 : Fin 2 → K) ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := by
        rw [hs]
        exact Submodule.mem_top
      obtain ⟨c1, c2, hc⟩ := Submodule.mem_span_pair.mp he0
      obtain ⟨c3, c4, hc'⟩ := Submodule.mem_span_pair.mp he1
      have h1 : c1 * a 0 + c2 * b 0 = 1 := by simpa using congrFun hc 0
      have h2 : c1 * a 1 + c2 * b 1 = 0 := by simpa using congrFun hc 1
      have h3 : c3 * a 0 + c4 * b 0 = 0 := by simpa using congrFun hc' 0
      have h4 : c3 * a 1 + c4 * b 1 = 1 := by simpa using congrFun hc' 1
      have key : (a 0 * b 1 - a 1 * b 0) * (c1 * c4 - c2 * c3) = 1 := by
        linear_combination (c3 * a 1 + c4 * b 1) * h1 + h4 - (c3 * a 0 + c4 * b 0) * h2
      rw [hd, zero_mul] at key
      exact zero_ne_one key
    · intro hd
      rw [Submodule.eq_top_iff']
      intro x
      have hx : x = ((x 0 * b 1 - x 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹) • a +
          ((a 0 * x 1 - a 1 * x 0) * (a 0 * b 1 - a 1 * b 0)⁻¹) • b := by
        have hx0 : x 0 = (x 0 * b 1 - x 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * a 0 +
            (a 0 * x 1 - a 1 * x 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * b 0 := by
          linear_combination (-(x 0)) * mul_inv_cancel₀ hd
        have hx1 : x 1 = (x 0 * b 1 - x 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * a 1 +
            (a 0 * x 1 - a 1 * x 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * b 1 := by
          linear_combination (-(x 1)) * mul_inv_cancel₀ hd
        funext i
        fin_cases i
        · exact hx0
        · exact hx1
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨hspan.trans hprod.symm, hprod⟩
