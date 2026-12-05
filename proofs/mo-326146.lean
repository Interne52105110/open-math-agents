import OMAStatements.S_mo_326146
import Mathlib

/-!
Let `M` be the `n × 10` matrix whose rows are the ten monomials evaluated at the points.
The linear map `c ↦ M c` goes from a space of dimension 10 to one of dimension `n < 10`,
so its kernel is nonzero; any nonzero kernel vector is the wanted coefficient vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let M : Matrix (Fin n) (Fin 10) ℂ := fun i j => OMA.S_mo_326146.monomials (p i) j
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have h : Matrix.mulVec M c i = 0 := congrFun (LinearMap.mem_ker.mp hc) i
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
