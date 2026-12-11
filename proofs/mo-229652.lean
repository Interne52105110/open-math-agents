import OMAStatements.S_mo_229652
import Mathlib

/-!
The statement is false: take `H = ℂ`, any von Neumann algebra `M` on it, `ξ = 1`, `ζ = -1`.
The support of `ξ` and of `ζ` is the identity (an operator on `ℂ` fixing a nonzero vector is the
identity), while `ξ + ζ = 0` has support `0`, and `0 * 1 ≠ 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := by
  intro hmain
  have M : VonNeumannAlgebra ℂ :=
    ⟨StarSubalgebra.centralizer ℂ Set.univ, Set.centralizer_centralizer_centralizer _⟩
  have hp : OMA.S_mo_229652.IsSupport M (1 : ℂ) (1 : ℂ →L[ℂ] ℂ) :=
    ⟨one_mem M, IsStarProjection.one _, rfl, fun q _ _ hq => by
      rw [mul_one]
      exact ContinuousLinearMap.ext_ring hq⟩
  have hq' : OMA.S_mo_229652.IsSupport M (-1 : ℂ) (1 : ℂ →L[ℂ] ℂ) :=
    ⟨one_mem M, IsStarProjection.one _, rfl, fun q _ _ hq => by
      rw [mul_one]
      rw [map_neg] at hq
      exact ContinuousLinearMap.ext_ring (neg_inj.mp hq)⟩
  have hr : OMA.S_mo_229652.IsSupport M ((1 : ℂ) + -1) (0 : ℂ →L[ℂ] ℂ) :=
    ⟨zero_mem M, IsStarProjection.zero _, by simp, fun q _ _ _ => mul_zero q⟩
  have h1 := (hmain ℂ M 1 (-1) 1 1 0 hp hq' hr).1
  have h2 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h1
  simp at h2
