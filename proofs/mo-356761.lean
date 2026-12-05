import OMAStatements.S_mo_356761
import Mathlib

/-!
Take a dense sequence D in X and set h (x, y) = inf over n of (f_(D n) y + L * dist x (D n)),
where f_x is the real Radon-Nikodym derivative. It is a countable infimum of jointly measurable
functions. For fixed y the family is bounded below either at every x or at none; in the first case
the infimum of L-Lipschitz functions is L-Lipschitz, in the second it is the constant 0. For fixed
x, outside a null set f_x y is a lower bound of the family and is approached along D n tending to x.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  intro X Y _ _ _ _ _ _ μ _ g _ _ L hL
  obtain ⟨D, hD⟩ : ∃ D : ℕ → X, DenseRange D := ⟨_, TopologicalSpace.denseRange_denseSeq X⟩
  obtain ⟨h, hdef⟩ : ∃ h : X × Y → ℝ, ∀ p, h p =
      ⨅ n, (((g (D n)).rnDeriv μ p.2).toReal + (L : ℝ) * dist p.1 (D n)) := ⟨_, fun _ => rfl⟩
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [show h = fun p => ⨅ n, (((g (D n)).rnDeriv μ p.2).toReal + (L : ℝ) * dist p.1 (D n))
      from funext hdef]
    refine Measurable.iInf (fun n => ?_)
    have h1 : Measurable fun p : X × Y => ((g (D n)).rnDeriv μ p.2).toReal :=
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd).ennreal_toReal
    have h2 : Measurable fun p : X × Y => dist p.1 (D n) :=
      (continuous_id.dist continuous_const).measurable.comp measurable_fst
    exact h1.add (h2.const_mul _)
  · intro y
    obtain ⟨a, ha⟩ : ∃ a : X → ℕ → ℝ, ∀ x n,
        a x n = ((g (D n)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D n) := ⟨_, fun _ _ => rfl⟩
    have hh : ∀ x, h (x, y) = ⨅ n, a x n := by
      intro x
      rw [hdef]
      exact iInf_congr (fun n => (ha x n).symm)
    have hL0 : (0 : ℝ) ≤ L := L.2
    have hstep : ∀ x x' n, a x n ≤ a x' n + (L : ℝ) * dist x x' := by
      intro x x' n
      rw [ha, ha]
      have h2 := dist_triangle x x' (D n)
      have h3 : (L : ℝ) * dist x (D n) ≤ L * dist x x' + L * dist x' (D n) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h2 hL0
      linarith
    have hbdd : ∀ x x' : X, BddBelow (Set.range (a x')) → BddBelow (Set.range (a x)) := by
      rintro x x' ⟨m, hm⟩
      refine ⟨m - L * dist x x', ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 : m ≤ a x' n := hm ⟨n, rfl⟩
      have h2 := hstep x' x n
      rw [dist_comm x' x] at h2
      linarith
    apply LipschitzWith.of_le_add_mul
    intro x x'
    show h (x, y) ≤ h (x', y) + (L : ℝ) * dist x x'
    rw [hh, hh]
    by_cases hb : BddBelow (Set.range (a x'))
    · have hbx := hbdd x x' hb
      rw [← sub_le_iff_le_add]
      apply le_ciInf
      intro n
      have h1 : (⨅ m, a x m) ≤ a x n := ciInf_le hbx n
      have h2 := hstep x x' n
      linarith
    · have hbx : ¬ BddBelow (Set.range (a x)) := fun h' => hb (hbdd x' x h')
      rw [Real.iInf_of_not_bddBelow hb, Real.iInf_of_not_bddBelow hbx]
      have := mul_nonneg hL0 (dist_nonneg (x := x) (y := x'))
      linarith
  · intro x
    have key : ∀ᵐ y ∂μ, ∀ n, dist ((g x).rnDeriv μ y).toReal ((g (D n)).rnDeriv μ y).toReal ≤
        L * dist x (D n) := ae_all_iff.mpr (fun n => hL x (D n))
    filter_upwards [key] with y hy
    rw [hdef]
    show (⨅ n, (((g (D n)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D n))) =
      ((g x).rnDeriv μ y).toReal
    have hL0 : (0 : ℝ) ≤ L := L.2
    have hlow : ∀ n, ((g x).rnDeriv μ y).toReal ≤
        ((g (D n)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D n) := by
      intro n
      have h1 := hy n
      rw [Real.dist_eq] at h1
      have h2 := (abs_le.mp h1).2
      linarith
    have hbx : BddBelow (Set.range fun n =>
        ((g (D n)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D n)) := by
      refine ⟨((g x).rnDeriv μ y).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hlow n
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hpos : (0 : ℝ) < 2 * L + 1 := by linarith
      have hδ0 : (0 : ℝ) < ε / (2 * L + 1) := div_pos hε hpos
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hD x (ε / (2 * L + 1)) hδ0
      have hδ : ε / (2 * L + 1) * (2 * L + 1) = ε := div_mul_cancel₀ ε hpos.ne'
      have h1 : (⨅ m, (((g (D m)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D m))) ≤
          ((g (D n)).rnDeriv μ y).toReal + (L : ℝ) * dist x (D n) := ciInf_le hbx n
      have h2 := hy n
      rw [Real.dist_eq] at h2
      have h3 := (abs_le.mp h2).1
      have h4 : (L : ℝ) * dist x (D n) ≤ L * (ε / (2 * L + 1)) :=
        mul_le_mul_of_nonneg_left hn.le hL0
      linarith
    · exact le_ciInf hlow
