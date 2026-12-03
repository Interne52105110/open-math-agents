import OMAStatements.S_mo_244456
import Mathlib

/-!
Evaluation at a real t is continuous into GL with its standard topology, so for fixed A B the map
t ↦ d(ev_t A, ev_t B) is continuous on the compact interval [0,1], hence bounded. The supremum then
satisfies the metric axioms pointwise; separation uses that two polynomials agreeing on [0,1] are
equal. Left invariance follows from multiplicativity of evaluation, and evaluation of constants is
the identity.
-/

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_244456.main := by
  intro n
  have hev : ∀ A : GL (Fin n) ℝ[X],
      Continuous (fun t : ℝ => OMA.S_mo_244456.evaluate n t A) := by
    intro A
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j => ?_
      show Continuous fun t : ℝ => ((A : Matrix (Fin n) (Fin n) ℝ[X]) i j).eval t
      exact Polynomial.continuous _
    · refine continuous_matrix fun i j => ?_
      show Continuous fun t : ℝ =>
        (((A⁻¹ : GL (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X]) i j).eval t
      exact Polynomial.continuous _
  intro m hcont hinv
  let d : GL (Fin n) ℝ → GL (Fin n) ℝ → ℝ := fun x y => @dist _ m.toDist x y
  let φ : GL (Fin n) ℝ[X] → GL (Fin n) ℝ[X] → Set.Icc (0:ℝ) 1 → ℝ :=
    fun A B t => d (OMA.S_mo_244456.evaluate n t A) (OMA.S_mo_244456.evaluate n t B)
  have hbdd : ∀ A B, BddAbove (Set.range (φ A B)) := by
    intro A B
    have hval : Continuous (Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) := continuous_subtype_val
    have hc : Continuous (φ A B) := by
      have := hcont.comp (((hev A).comp hval).prodMk ((hev B).comp hval))
      exact this
    exact (isCompact_range hc).bddAbove
  have hne : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let M : MetricSpace (GL (Fin n) ℝ[X]) :=
    { dist := fun A B => ⨆ t, φ A B t
      dist_self := fun A => by
        show (⨆ t, φ A A t) = 0
        rw [show φ A A = fun _ => 0 from funext fun t => @dist_self _ m.toPseudoMetricSpace _]
        exact ciSup_const
      dist_comm := fun A B => by
        show (⨆ t, φ A B t) = ⨆ t, φ B A t
        rw [show φ A B = φ B A from funext fun t => @dist_comm _ m.toPseudoMetricSpace _ _]
      dist_triangle := fun A B C => by
        show (⨆ t, φ A C t) ≤ (⨆ t, φ A B t) + ⨆ t, φ B C t
        refine ciSup_le fun t => ?_
        calc φ A C t ≤ φ A B t + φ B C t := @dist_triangle _ m.toPseudoMetricSpace _ _ _
          _ ≤ _ := add_le_add (le_ciSup (hbdd A B) t) (le_ciSup (hbdd B C) t)
      eq_of_dist_eq_zero := fun {A B} h => by
        have h' : (⨆ t, φ A B t) = 0 := h
        have hev0 : ∀ t : Set.Icc (0:ℝ) 1,
            OMA.S_mo_244456.evaluate n t A = OMA.S_mo_244456.evaluate n t B := by
          intro t
          apply @eq_of_dist_eq_zero _ m
          exact le_antisymm ((le_ciSup (hbdd A B) t).trans h'.le)
            (@dist_nonneg _ m.toPseudoMetricSpace _ _)
        refine Units.ext (Matrix.ext fun i j => ?_)
        apply Polynomial.eq_of_infinite_eval_eq
        refine (Set.Icc_infinite (by norm_num : (0:ℝ) < 1)).mono fun x hx => ?_
        exact congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j)
          (hev0 ⟨x, hx⟩) }
  refine ⟨M, fun A B => rfl, fun A B C => ?_, fun A B => ?_⟩
  · show (⨆ t, φ (A * B) (A * C) t) = ⨆ t, φ B C t
    congr 1
    funext t
    show d (OMA.S_mo_244456.evaluate n t (A * B)) (OMA.S_mo_244456.evaluate n t (A * C)) =
      d (OMA.S_mo_244456.evaluate n t B) (OMA.S_mo_244456.evaluate n t C)
    rw [map_mul, map_mul]
    exact hinv _ _ _
  · show (⨆ t, φ (OMA.S_mo_244456.constants n A) (OMA.S_mo_244456.constants n B) t) = d A B
    have hc : ∀ (t : ℝ) (g : GL (Fin n) ℝ),
        OMA.S_mo_244456.evaluate n t (OMA.S_mo_244456.constants n g) = g := by
      intro t g
      ext i j
      show Polynomial.eval t (Polynomial.C ((g : Matrix (Fin n) (Fin n) ℝ) i j)) =
        (g : Matrix (Fin n) (Fin n) ℝ) i j
      exact Polynomial.eval_C
    have hφ : ∀ t : Set.Icc (0:ℝ) 1,
        φ (OMA.S_mo_244456.constants n A) (OMA.S_mo_244456.constants n B) t = d A B := by
      intro t
      show d (OMA.S_mo_244456.evaluate n t (OMA.S_mo_244456.constants n A))
        (OMA.S_mo_244456.evaluate n t (OMA.S_mo_244456.constants n B)) = d A B
      rw [hc, hc]
    rw [show φ (OMA.S_mo_244456.constants n A) (OMA.S_mo_244456.constants n B) =
      fun _ => d A B from funext hφ]
    exact ciSup_const
