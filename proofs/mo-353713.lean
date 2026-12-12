import OMAStatements.S_mo_353713
import Mathlib

/-!
The linear isomorphism `span {u} ≃ span {v}` sending `u` to `v` extends to a linear
automorphism `g` of `F^n` (`Submodule.exists_linearEquiv_restrict_eq`); its matrix
`toMatrix' g` is invertible with inverse `toMatrix' g.symm` and sends `u` to `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353713.main := by
  intro F _ n u v hu hv
  let f : (Submodule.span F {u}) ≃ₗ[F] (Submodule.span F {v}) :=
    (LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) u hu).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) v hv)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hf : f ⟨u, Submodule.mem_span_singleton_self u⟩ =
      ⟨v, Submodule.mem_span_singleton_self v⟩ := by
    simp only [f, LinearEquiv.trans_apply]
    rw [← LinearEquiv.toSpanNonzeroSingleton_one F (Fin n → F) u hu,
      LinearEquiv.symm_apply_apply, LinearEquiv.toSpanNonzeroSingleton_one]
  have hgu : g u = v := by
    calc g u = ((f ⟨u, Submodule.mem_span_singleton_self u⟩ : Submodule.span F {v}) :
          Fin n → F) := (hg ⟨u, Submodule.mem_span_singleton_self u⟩).symm
      _ = v := by rw [hf]
  let M : Matrix.GeneralLinearGroup (Fin n) F :=
    ⟨LinearMap.toMatrix' (g : (Fin n → F) →ₗ[F] (Fin n → F)),
      LinearMap.toMatrix' (g.symm : (Fin n → F) →ₗ[F] (Fin n → F)),
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  refine ⟨M, ?_⟩
  change Matrix.mulVec (LinearMap.toMatrix' (g : (Fin n → F) →ₗ[F] (Fin n → F))) u = v
  rw [LinearMap.toMatrix'_mulVec]
  exact hgu
