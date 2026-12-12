import OMAStatements.S_mo_423858
import Mathlib

/-!
Baire gives a submodule with interior, so scaling gives every vector.
Exponential decay at the larger endpoint separates the two bands.
-/

open OMA.S_mo_423858 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  constructor
  · intro X _ _ _ _ _ E hc hp hu hB
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hu
    have h : NeBot (nhdsWithin 0 {x : ℝ | IsUnit x}) := by
      simp only [isUnit_iff_ne_zero]
      exact inferInstanceAs (NeBot (nhdsWithin (0 : ℝ) ({0}ᶜ)))
    apply hp i
    rw [(E i).eq_top_of_nonempty_interior' hi]
    rfl
  intro n
  let a := 1 / ((n : ℝ) + 1)
  let b := 1 / ((n : ℝ) + 2)
  have hba : b < a := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor
  · intro c hc
    unfold analyticBand at hc ⊢
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hc
    intro k
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba.le (Nat.cast_nonneg k))) (abs_nonneg _)
  · let c := fun k : ℕ => Real.exp (-(a * k))
    have test (r : ℝ) : c ∈ analyticBand r ↔ r - a < 0 := by
      rw [← Real.summable_exp_nat_mul_iff]
      change Summable (fun k : ℕ => |c k| * Real.exp (r * k)) ↔ _
      have e : (fun k : ℕ => |c k| * Real.exp (r * k)) =
          fun k : ℕ => Real.exp (k * (r - a)) := by
        funext k
        dsimp [c]
        rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        ring_nf
      rw [e]
    exact ⟨c, (test b).mpr (sub_neg.mpr hba), fun h => (lt_irrefl a) (sub_neg.mp ((test a).mp h))⟩
