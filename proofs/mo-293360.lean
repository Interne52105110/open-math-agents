import OMAStatements.S_mo_293360
import Mathlib

/-!
The orthogonal projection of `-∇f(x)` onto the range `K` of the adjoint `B` lies in `K`, so it is `B μ`
for some `μ`. Then `∇f(x) + B μ` is orthogonal to `K`, and for any `ν` the vector `∇f(x) + B ν` is the sum
of `∇f(x) + B μ` and of `B ν - B μ ∈ K`; Pythagoras gives the inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x _ _ B K
  obtain ⟨μ, hμ⟩ :=
    LinearMap.mem_range.mp (Submodule.starProjection_apply_mem K (-gradient f x))
  have hμ' : B μ = K.starProjection (-gradient f x) := hμ
  refine ⟨μ, hμ', fun ν => ?_⟩
  have hw : gradient f x + B μ ∈ Submodule.orthogonal K := by
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := K) (-gradient f x)
    have e : gradient f x + B μ = -(-gradient f x - K.starProjection (-gradient f x)) := by
      rw [← hμ']
      abel
    rw [e]
    exact (Submodule.orthogonal K).neg_mem h1
  have hk : B ν - B μ ∈ K :=
    K.sub_mem (LinearMap.mem_range_self B.toLinearMap ν) (LinearMap.mem_range_self B.toLinearMap μ)
  have hin : inner ℝ (gradient f x + B μ) (B ν - B μ) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hk hw
  have e : gradient f x + B ν = (gradient f x + B μ) + (B ν - B μ) := by abel
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_real hin
  rw [e]
  linarith [mul_self_nonneg ‖B ν - B μ‖]
