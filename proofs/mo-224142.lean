import OMAStatements.S_mo_224142
import Mathlib

/-!
Differentiate along the level curves. Identify the common kernel with
the orthogonal complement and use rank-nullity.
-/

open OMA.S_mo_224142 Filter Topology Module in
theorem OMA.solution : type_of% @OMA.S_mo_224142.main := by
  intro E L _ _ _ _ _ _ B A μ D x hn hr hd hb hc
  have tang (γ : ℝ → E) (v : E) (hx : γ 0 = x) (hv : HasDerivAt γ v 0)
      (he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) : v ∈ linearFiber D := by
    rw [linearFiber, Submodule.mem_iInf]
    intro η
    change D η v = 0
    have h := (hd η).comp_hasDerivAt_of_eq 0 hv hx.symm
    exact h.unique ((hasDerivAt_const (0 : ℝ) (μ η x)).congr_of_eventuallyEq
      (he.mono fun _ ht => ht η))
  have eq : linearFiber D = B.orthogonal A.range := by
    ext v
    rw [linearFiber, Submodule.mem_iInf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro h _ ⟨ξ, rfl⟩
      rw [← hb]
      exact h ξ
    · intro h ξ
      change D ξ v = 0
      rw [hb]
      exact h _ ⟨ξ, rfl⟩
  refine ⟨tang, eq, ?_, ?_, ?_⟩
  · rw [eq, LinearMap.BilinForm.orthogonal_orthogonal hn hr]
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨γ, hx, hv, he⟩ := hc ξ
    exact tang γ _ hx hv he
  · rw [eq]
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) A.range
    rw [hn.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h
    have := A.finrank_range_add_finrank_ker
    omega
