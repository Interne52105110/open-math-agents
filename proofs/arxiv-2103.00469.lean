import OMAStatements.S_arxiv_2103_00469
import Mathlib

/-!
The integral against the mixture splits as κ times the value at the atom m plus (1 - κ) times the
integral against μ. The other two claims follow: at p = m the atom term vanishes, and for p ≠ m
the strict inequality of μ survives multiplication by 1 - κ > 0, the atom term being nonnegative.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ hκ0 hκ1 hint hmin
  have hA : ∀ p : M, OMA.S_arxiv_2103_00469.frechet (OMA.S_arxiv_2103_00469.mixAt μ m κ) p =
      κ * dist p m ^ 2 + (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p := by
    intro p
    unfold OMA.S_arxiv_2103_00469.frechet OMA.S_arxiv_2103_00469.mixAt
    have h1 : Integrable (fun x : M => dist x p ^ 2) (ENNReal.ofReal κ • Measure.dirac m) :=
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : M => dist x p ^ 2) (ENNReal.ofReal (1 - κ) • μ) :=
      (hint p).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hκ0.le, ENNReal.toReal_ofReal (by linarith), dist_comm m p,
      smul_eq_mul, smul_eq_mul]
  have hC : OMA.S_arxiv_2103_00469.frechet (OMA.S_arxiv_2103_00469.mixAt μ m κ) m =
      (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ m := by
    rw [hA m, dist_self]
    ring
  refine ⟨hA, fun p hp => ?_, hC⟩
  rw [hC, hA p]
  have h1 := hmin p hp
  have h2 : 0 ≤ κ * dist p m ^ 2 := by positivity
  nlinarith
