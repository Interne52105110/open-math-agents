import OMAStatements.S_mo_417198
import Mathlib

/-!
Finiteness: a submodule is determined by its carrier, a subset of a finite type.
Dimensions: `finrank_bot`, `finrank_top`, strict monotonicity of `finrank` on submodules.
Covering: if `U ⋖ V` pick `v ∈ V \ U`; then `U ⊔ span {v} = V` and its dimension is `finrank U + 1`.
Upper intervals: `Set.Ici U` is order isomorphic to the submodules of the quotient, which is
linearly equivalent to `Fin i → K` since both have dimension `i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417198.main := by
  intro K _ _
  refine ⟨fun n => ⟨?_, finrank_bot K _, ?_, fun U V h => Submodule.finrank_lt_finrank_of_lt h, ?_⟩, ?_⟩
  · exact Finite.of_injective (fun S : Submodule K (Fin n → K) => (S : Set (Fin n → K)))
      SetLike.coe_injective
  · rw [finrank_top]
    exact Module.finrank_fin_fun (R := K) (n := n)
  · intro U V h
    obtain ⟨v, hvV, hvU⟩ := SetLike.exists_of_lt h.lt
    have hWV : U ⊔ Submodule.span K {v} ≤ V :=
      sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvV)
    rcases h.eq_or_eq le_sup_left hWV with hW | hW
    · have hv : v ∈ U ⊔ Submodule.span K {v} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      rw [hW] at hv
      exact absurd hv hvU
    · rw [← hW, Submodule.finrank_sup_span_singleton hvU]
  · intro n i U hU
    have h1 := U.finrank_quotient_add_finrank
    have h2 := Module.finrank_fin_fun (R := K) (n := n)
    have h3 := Module.finrank_fin_fun (R := K) (n := i)
    have hq : Module.finrank K ((Fin n → K) ⧸ U) = Module.finrank K (Fin i → K) := by
      omega
    obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hq
    exact ⟨(Submodule.comapMkQRelIso U).symm.trans (Submodule.orderIsoMapComap e)⟩
