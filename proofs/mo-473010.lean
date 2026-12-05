import OMAStatements.S_mo_473010
import Mathlib

/-!
For every basis, the contraction of an endomorphism f is the sum of the diagonal coefficients
of its matrix, that is LinearMap.trace f. The four claims then follow from the usual properties
of the trace (character, trace of the identity, trace of a tensor product, trace on k).
-/

theorem OMA.solution : type_of% @OMA.S_mo_473010.main := by
  intro k V _ _ _ G W _ _ _ _ _ _ ι κ _ _ b c ρ
  classical
  have hV : ∀ f : V →ₗ[k] V, OMA.S_mo_473010.contraction b f = LinearMap.trace k V f := by
    intro f
    unfold OMA.S_mo_473010.contraction
    rw [LinearMap.trace_eq_matrix_trace k b f, Matrix.trace]
    simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply,
      LinearMap.id_coe, id_eq, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  have hW : ∀ f : W →ₗ[k] W, OMA.S_mo_473010.contraction c f = LinearMap.trace k W f := by
    intro f
    unfold OMA.S_mo_473010.contraction
    rw [LinearMap.trace_eq_matrix_trace k c f, Matrix.trace]
    simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply,
      LinearMap.id_coe, id_eq, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  have hT : ∀ f : TensorProduct k V W →ₗ[k] TensorProduct k V W,
      OMA.S_mo_473010.contraction (b.tensorProduct c) f =
        LinearMap.trace k (TensorProduct k V W) f := by
    intro f
    unfold OMA.S_mo_473010.contraction
    rw [LinearMap.trace_eq_matrix_trace k (b.tensorProduct c) f, Matrix.trace]
    simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply,
      LinearMap.id_coe, id_eq, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  have hk : ∀ f : k →ₗ[k] k,
      OMA.S_mo_473010.contraction (Module.Basis.singleton Unit k) f = LinearMap.trace k k f := by
    intro f
    unfold OMA.S_mo_473010.contraction
    rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.singleton Unit k) f, Matrix.trace]
    simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply,
      LinearMap.id_coe, id_eq, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  refine ⟨fun g => hV _, ?_, fun f h => ?_, fun a => ?_⟩
  · rw [hV, map_one, LinearMap.trace_one]
  · rw [hT, hV, hW, LinearMap.trace_tensorProduct']
  · rw [hk, map_smul, LinearMap.trace_id, Module.finrank_self]
    simp
