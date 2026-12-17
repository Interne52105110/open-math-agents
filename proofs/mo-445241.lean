import OMAStatements.S_mo_445241
import Mathlib

/-!
Combine the successive factors into a single power, then apply the two
characterizations of analytic order.
-/

open OMA.S_mo_445241 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_445241.main := by
  intro γ C x k _ _ ha
  have aux (n : ℕ) (f : ℝ → ℝ) (hf : AnalyticAt ℝ f x) : SeparatesAfter x n f ↔
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x ≠ 0 ∧
        ∀ᶠ z in 𝓝 x, f z = (z - x) ^ n * g z := by
    induction n generalizing f with
    | zero =>
      rw [SeparatesAfter]
      constructor
      · intro h
        exact ⟨f, hf, h, by simp⟩
      · rintro ⟨g, _, h, e⟩
        rw [e.self_of_nhds]
        simpa using h
    | succ n ih =>
      rw [SeparatesAfter]
      constructor
      · rintro ⟨g, hg, e, h⟩
        obtain ⟨u, hu, hn, eu⟩ := (ih g hg).mp h
        refine ⟨u, hu, hn, ?_⟩
        filter_upwards [e, eu] with z hz hz'
        rw [hz, hz', pow_succ', mul_assoc]
      · rintro ⟨u, hu, hn, e⟩
        have hg : AnalyticAt ℝ (fun z => (z - x) ^ n * u z) x :=
          ((analyticAt_id.sub analyticAt_const).pow n).mul hu
        refine ⟨_, hg, ?_, (ih _ hg).mpr ⟨u, hu, hn, Filter.Eventually.of_forall fun _ => rfl⟩⟩
        filter_upwards [e] with z hz
        rw [hz, pow_succ', mul_assoc]
  rw [HasContactOrder, ← analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha,
    ha.analyticOrderAt_eq_natCast, aux k _ ha]
  simp only [smul_eq_mul]
