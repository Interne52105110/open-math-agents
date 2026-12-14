import OMAStatements.S_mo_342988
import Mathlib

/-!
Independence gives a product law. Integrate first in the noise at a
fixed input, where all terms are integrable and the mixed term vanishes.
The outer nonnegative integral allows infinite prediction error.
-/

open OMA.S_mo_342988 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_342988.main := by
  intro Ω _ m n μ _ X ε hX hε hindep hsecond hcenter f hf
  have hm : Measurable (fun ω => (X ω, f (X ω) + ε ω)) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_⟩
  have raw (g : Vec m → Vec n) (hg : Measurable g) :
      modelRisk (modelLaw μ X ε f) g =
      ∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ :=
    lintegral_map (f := fun z : Vec m × Vec n => ENNReal.ofReal (sqDist (g z.1) z.2))
      (by unfold sqDist; fun_prop) hm
  let N := ∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ
  have inner (a b : Vec n) :
      (∫⁻ ω, ENNReal.ofReal (sqDist a (b + ε ω)) ∂μ) =
      N + ENNReal.ofReal (sqDist a b) := by
    let D (i : Fin n) (ω : Ω) := 2 * (a i - b i) * ε ω i
    have hd (i : Fin n) : Integrable (D i) μ :=
      ((hsecond i).integrable (by norm_num)).const_mul _
    have hi : Integrable (fun ω => sqDist (ε ω) 0) μ := by
      simp only [sqDist, Pi.zero_apply, sub_zero]
      exact integrable_finsetSum _ fun i _ => (hsecond i).integrable_sq
    have hj : Integrable (fun ω => ∑ i, D i ω) μ :=
      integrable_finsetSum _ fun i _ => hd i
    have eq : (fun ω => sqDist a (b + ε ω)) =
        fun ω => sqDist (ε ω) 0 - (∑ i, D i ω) + sqDist a b := by
      funext ω
      unfold sqDist
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [D, Pi.add_apply, Pi.zero_apply]
      ring
    have hk : Integrable (fun ω => sqDist a (b + ε ω)) μ := by
      rw [eq]
      exact (hi.sub hj).add (integrable_const _)
    have pos (u v : Vec n) : 0 ≤ sqDist u v :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz : (∫ ω, ∑ i, D i ω ∂μ) = 0 := by
      rw [integral_finsetSum _ (fun i _ => hd i)]
      apply Finset.sum_eq_zero
      intro i _
      unfold D
      rw [integral_const_mul, hcenter, mul_zero]
    have hij : Integrable (fun ω => sqDist (ε ω) 0 - ∑ i, D i ω) μ := hi.sub hj
    unfold N
    rw [← ofReal_integral_eq_lintegral_ofReal hk (Filter.Eventually.of_forall fun _ => pos _ _),
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => pos _ _),
      eq, integral_add hij (integrable_const (sqDist a b)), integral_sub hi hj, hz, sub_zero,
      integral_const, probReal_univ, one_smul,
      ENNReal.ofReal_add (integral_nonneg fun _ => pos _ _) (pos a b)]
  have splitRisk (g : Vec m → Vec n) (hg : Measurable g) :
      modelRisk (modelLaw μ X ε f) g =
        N + ∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω))) ∂μ := by
    let F (z : Vec m × Vec n) := ENNReal.ofReal (sqDist (g z.1) (f z.1 + z.2))
    have hF : Measurable F := by unfold F sqDist; fun_prop
    rw [raw g hg]
    change (∫⁻ ω, F (X ω, ε ω) ∂μ) = _
    rw [← lintegral_map hF (hX.prodMk hε),
      hindep.map_prod_eq_prod_map_map hX.aemeasurable hε.aemeasurable,
      lintegral_prod F hF.aemeasurable]
    have hx (x : Vec m) : (∫⁻ y, F (x,y) ∂μ.map ε) =
        N + ENNReal.ofReal (sqDist (g x) (f x)) := by
      have hFx : Measurable (fun y => F (x, y)) := by fun_prop
      rw [lintegral_map hFx hε]
      exact inner (g x) (f x)
    simp_rw [hx]
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.map_apply hX .univ,
      Set.preimage_univ, measure_univ, mul_one]
    exact congrArg (N + ·) (lintegral_map
      (f := fun x => ENNReal.ofReal (sqDist (g x) (f x))) (by unfold sqDist; fun_prop) hX)
  intro g hg
  refine ⟨raw g hg, splitRisk g hg, ?_⟩
  rw [splitRisk f hf, splitRisk g hg]
  have z (x : Vec m) : sqDist (f x) (f x) = 0 := by simp [sqDist]
  simp only [z, ENNReal.ofReal_zero, lintegral_zero, add_zero]
  exact le_add_right le_rfl
