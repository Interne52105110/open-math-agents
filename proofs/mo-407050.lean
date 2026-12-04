import OMAStatements.S_mo_407050
import Mathlib

/-!
Everything is immediate on the one-point space. The operator is zero, so its kernel is the whole
space of sections `Unit → ℂ²`, of dimension `2 > 1`. A section vanishing at the only point is the
zero section, whose norm is `0`, not `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, fun ε hε x => lt_of_eq_of_lt (dist_self x) hε, ?_, ?_⟩
  · have h : LinearMap.ker OMA.S_mo_407050.dirac = ⊤ := LinearMap.ker_zero
    rw [h, finrank_top, Module.finrank_pi_fintype]
    simp
  · rintro ⟨σ, -, h1, h0⟩
    have hσ : σ = 0 := funext fun _ => h0
    rw [hσ, norm_zero] at h1
    exact zero_ne_one h1
