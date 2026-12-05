import OMAStatements.S_mo_47417
import Mathlib

/-!
Take for A the shear flow (x, s) ↦ (x + t s², s), stationary on the line s = 0, and for B the
trivial flow. On s = 0 both flows are the identity, so Φ = 0 works; on any line s ≠ 0 the flow A
moves points while B does not, so no orbit equivalence exists there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_47417.main := by
  refine ⟨fun t z => (z.1 + t * z.2 ^ 2, z.2), fun _ z => z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · exact contDiff_snd
  · intro z
    exact Prod.ext (by simp) rfl
  · intro t u z
    exact Prod.ext (by show z.1 + (t + u) * z.2 ^ 2 = z.1 + u * z.2 ^ 2 + t * z.2 ^ 2; ring) rfl
  · intro z
    rfl
  · intro t u z
    rfl
  · intro t x s
    exact ⟨rfl, rfl⟩
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    intro t x
    exact Prod.ext (by simp) rfl
  · intro δ hδ
    refine ⟨δ / 2, ?_, ?_, ?_⟩
    · rw [abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    · exact ne_of_gt (half_pos hδ)
    · rintro ⟨Ψ, hΨ⟩
      have h := congrArg Prod.fst (hΨ 1 0)
      simp only [one_mul, zero_add] at h
      have h2 : δ / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      exact (ne_of_gt (half_pos hδ)) h2
