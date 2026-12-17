import OMAStatements.S_mo_220553
import Mathlib

/-!
Homogeneity makes the radial second derivative zero, so every tangent
vector vanishes. Charts then give open singletons with only constant paths.
-/

open OMA.S_mo_220553 Set Filter Topology Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_220553.main := by
  intro E _ _ M _ _ _ _ _ _ F h p
  have hz (x : M) (v : TangentSpace (𝓘(ℝ, E)) x) : v = 0 := by
    by_contra hv
    have hh := h.positive_hessian x v v hv hv
    have he : (fun t : ℝ => F ⟨x, v + t • v⟩) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => (1 + t) * F ⟨x, v⟩) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      change (-1 : ℝ) < t at ht
      rw [← h.homogeneous x v (1 + t) (by linarith), add_smul, one_smul]
    rw [he.deriv.deriv_eq] at hh
    have hd : deriv (fun t : ℝ => (1 + t) * F ⟨x, v⟩) = fun _ => F ⟨x, v⟩ := by
      funext t
      rw [(((hasDerivAt_id' t).const_add 1).mul_const (F ⟨x, v⟩)).deriv, one_mul]
    rw [hd, deriv_const] at hh
    exact (lt_irrefl _ hh)
  have he (v : E) : v = 0 := hz p v
  have ho : IsOpen ({p} : Set M) := by
    have hs : (chartAt E p).source = {p} := by
      ext x
      constructor
      · intro hx
        exact (chartAt E p).injOn hx (mem_chart_source E p)
          ((he _).trans (he _).symm)
      · intro hx
        change x = p at hx
        subst x
        exact mem_chart_source E p
    rw [← hs]
    exact (chartAt E p).open_source
  have hf (x : M) (v : TangentSpace (𝓘(ℝ, E)) x) : F ⟨x, v⟩ = 0 := by
    have hh := h.homogeneous x v 2 (by norm_num)
    rw [hz x v, smul_zero] at hh
    rw [hz x v]
    linarith
  refine ⟨fun _ => {p}, fun _ => ⟨ho, rfl, ?_⟩, fun V hV =>
    ⟨0, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)⟩⟩
  intro x hx y hy
  change x = p at hx
  change y = p at hy
  subst x y
  refine ⟨Path.refl p, ⟨?_, fun _ => rfl⟩, ?_⟩
  · have hg : ⇑(Path.refl p).extend = fun _ => p := by
      funext t
      rfl
    unfold IsGeodesic
    dsimp only
    rw [hg]
    refine ⟨contMDiffOn_const, ⟨0, fun t _ => hf _ _⟩, ?_⟩
    intro t _
    refine ⟨1, one_pos, ?_⟩
    intro a _ b _ _ η _ _ _
    simp [length, speed, hf]
  · intro γ hγ
    ext t
    exact hγ.2 t
