import OMAStatements.S_mo_163381
import Mathlib

/-!
The function is the projection `(x, t) ↦ t`. Its derivative in `t` is `1`, it is constant in
`x`, it vanishes at `t = 0`, it is `1`-Lipschitz, it is bounded by `T` on the slab `0 ≤ t ≤ T`,
and it takes arbitrarily large values on `t ≥ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n u
  refine ⟨fun x t => ⟨hasDerivAt_id' t, hasFDerivAt_const t x⟩, fun x => rfl,
    LipschitzWith.prod_snd, ?_, ?_⟩
  · intro T _ p hp
    obtain ⟨_, h0, hT⟩ := hp
    show ‖p.2‖ ≤ T
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hT
  · rintro ⟨M, hM⟩
    have hmem : max M 0 + 1 ∈ u '' (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
      refine ⟨((0 : EuclideanSpace ℝ (Fin n)), max M 0 + 1), ⟨Set.mem_univ _, ?_⟩, rfl⟩
      show (0 : ℝ) ≤ max M 0 + 1
      linarith [le_max_right M 0]
    have h := hM hmem
    linarith [le_max_left M 0]
