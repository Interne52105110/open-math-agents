import OMAStatements.S_mo_85441
import Mathlib

/-!
Each curve `s ↦ φ s a` is differentiable as a composition of the jointly smooth map with
`s ↦ (s, a)`. The velocity field is forced by property (2); the other properties follow
from the chain rule and `Equiv.symm_apply_apply`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_85441.main := by
  intro E _ _ φ hφ hinv _
  have D : ∀ a t, HasDerivAt (fun s => φ s a) (deriv (fun s => φ s a) t) t := by
    intro a t
    have h : Differentiable ℝ (fun s => φ s a) :=
      (hφ.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const a))
    exact (h t).hasDerivAt
  have hv : ∀ t a, deriv (fun s => φ s ((φ t).symm (φ t a))) t = deriv (fun s => φ s a) t := by
    intro t a
    rw [Equiv.symm_apply_apply]
  refine ⟨fun t x => deriv (fun s => φ s ((φ t).symm x)) t,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t a
    beta_reduce
    rw [hv]
    exact D a t
  · intro t x
    rfl
  · intro t x
    exact D ((φ t).symm x) t
  · intro t a
    beta_reduce
    rw [hv]
    exact ((hinv t).differentiable (by simp) (φ t a)).hasFDerivAt.comp_hasDerivAt t (D a t)
  · intro ψ t x
    beta_reduce
    rw [hv]
    exact D (ψ x) t
  · intro ψ hψ t x
    beta_reduce
    rw [hv]
    exact (hψ (φ t x)).hasFDerivAt.comp_hasDerivAt t (D x t)
  · rintro w ⟨-, h2, -⟩
    funext t x
    exact h2 t x
