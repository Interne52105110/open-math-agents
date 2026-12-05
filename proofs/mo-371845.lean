import OMAStatements.S_mo_371845
import Mathlib

/-!
The statement is false as formalised. Take d = 1 and ν the Dirac mass at (0, 0). Every function is
a.e. equal to a constant for a Dirac mass, so the integrability hypothesis holds, and two Lp classes
agree iff the functions agree at (0, 0). There every response equals sigmoid 0, so the Dirac masses
at 0 and at a nonzero weight have the same image although they are different.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371845.main) := by
  intro H
  have hae : ∀ f : ℝ × OMA.S_mo_371845.Weights 1 → ℝ,
      f =ᵐ[Measure.dirac ((0, 0) : ℝ × OMA.S_mo_371845.Weights 1)] (fun _ => f (0, 0)) := by
    intro f
    rw [Filter.EventuallyEq, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have hmem : ∀ ρ : OMA.S_mo_371845.P2 1, MemLp (OMA.S_mo_371845.response ρ) 2
      (Measure.dirac ((0, 0) : ℝ × OMA.S_mo_371845.Weights 1)) :=
    fun ρ => (memLp_const _).ae_eq (hae _).symm
  have hinj := H 1 one_pos (Measure.dirac ((0, 0) : ℝ × OMA.S_mo_371845.Weights 1))
    inferInstance hmem
  have hP : ∀ y : OMA.S_mo_371845.Weights 1,
      IsProbabilityMeasure (Measure.dirac y) ∧ MemLp id 2 (Measure.dirac y) := by
    intro y
    refine ⟨inferInstance, (memLp_const y).ae_eq ?_⟩
    rw [Filter.EventuallyEq, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have key : (Subtype.mk (Measure.dirac 0) (hP 0) : OMA.S_mo_371845.P2 1) =
      (Subtype.mk (Measure.dirac (EuclideanSpace.single 0 1)) (hP (EuclideanSpace.single 0 1)) :
        OMA.S_mo_371845.P2 1) := by
    apply hinj
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    refine (hae _).trans (Filter.EventuallyEq.trans ?_ (hae _).symm)
    refine Filter.Eventually.of_forall (fun _ => ?_)
    simp [OMA.S_mo_371845.response]
  have h2 := congrArg (fun ρ : OMA.S_mo_371845.P2 1 => ρ.val {0}) key
  simp at h2
