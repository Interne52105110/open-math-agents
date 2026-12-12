import OMAStatements.S_mo_383817
import Mathlib

/-!
Split the canonical free presentation by projectivity. Differentiate coefficients and tensor each differential with its index vector. The product rule on single terms extends by additivity.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_383817.main := by
  intro R A E _ _ _ _ _ _ _ hp
  obtain ⟨s, hs⟩ := Module.projective_def.mp hp
  let d := KaehlerDifferential.D R A
  let B : (E →₀ A) →ₗ[R] (E ⊗[A] KaehlerDifferential R A) :=
    Finsupp.lsum R fun x =>
      ((TensorProduct.mk A E (KaehlerDifferential R A) x).restrictScalars R).comp d.toLinearMap
  have single (x : E) (b : A) : B (Finsupp.single x b) = x ⊗ₜ[A] d b := by
    unfold B
    rw [Finsupp.lsum_single]
    rfl
  have law (a : A) (f : E →₀ A) :
      B (a • f) = a • B f + Finsupp.linearCombination A id f ⊗ₜ[A] d a := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [smul_add, map_add, hf, hg, map_add, map_add, smul_add, TensorProduct.add_tmul]
      abel
    | single x b =>
      rw [Finsupp.smul_single, smul_eq_mul, single, single, Finsupp.linearCombination_single,
        id_eq, d.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul' b]
  refine ⟨B.comp (s.restrictScalars R), ?_⟩
  intro a e
  change B (s (a • e)) = a • B (s e) + e ⊗ₜ[A] d a
  rw [map_smul, law, hs e]
