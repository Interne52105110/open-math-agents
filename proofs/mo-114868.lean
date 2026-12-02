import OMAStatements.S_mo_114868
import Mathlib

/-!
Let `K` be the set of points at distance at least `η` from every zero of `p`. It is closed, hence
compact. If `K` is empty every point is within `η` of a zero and any `δ` works. Otherwise `‖p‖`
attains a minimum `δ` on `K`, positive because points of `K` are not zeros. A function `q` within
`δ` of `p` cannot vanish at a point `x` of `K`, since then `‖p x‖ < δ`; so every zero of `q` is
outside `K`, that is, within `η` of a zero of `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η _
  have hKclosed : IsClosed {x : X | ∀ y, p y = 0 → η ≤ dist x y} := by
    have hK : {x : X | ∀ y, p y = 0 → η ≤ dist x y}
        = ⋂ y, ⋂ (_ : p y = 0), {x : X | η ≤ dist x y} := by
      ext x
      simp
    rw [hK]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  by_cases hne : {x : X | ∀ y, p y = 0 → η ≤ dist x y}.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hKclosed.isCompact.exists_isMinOn hne hp.norm.continuousOn
    have hpos : 0 < ‖p x₀‖ := by
      rw [norm_pos_iff]
      intro h0
      have h1 : η ≤ dist x₀ x₀ := hx₀ x₀ h0
      rw [dist_self] at h1
      linarith
    refine ⟨‖p x₀‖, hpos, fun q _ hq x hqx => ?_⟩
    by_contra hcon
    have hxK : x ∈ {x : X | ∀ y, p y = 0 → η ≤ dist x y} :=
      fun y hy => not_lt.mp fun hlt => hcon ⟨y, hy, hlt⟩
    have h1 : ‖p x₀‖ ≤ ‖p x‖ := isMinOn_iff.mp hmin x hxK
    have h2 := hq x
    rw [hqx, dist_zero_left] at h2
    linarith
  · refine ⟨1, one_pos, fun q _ _ x _ => ?_⟩
    by_contra hcon
    exact hne ⟨x, fun y hy => not_lt.mp fun hlt => hcon ⟨y, hy, hlt⟩⟩
