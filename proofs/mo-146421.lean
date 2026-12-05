import OMAStatements.S_mo_146421
import Mathlib

/-!
By induction, the expectation of f(C n) equals that of (step^[n] f)(C 0), which is
(step^[n] f)(1,1) since C 0 = (1,1) almost surely. So the sequence is the expectation of
g(frac(C n)), which tends to the expectation of g(Z) by dominated convergence (bound 1).
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ _ Ω _ P _ C Z hC _ hC0 hstep hZ g hg hg1
  have hit : ∀ (n : ℕ) (f : ℕ × ℕ → ENNReal), ∫⁻ ω, f (C n ω) ∂P =
      ∫⁻ ω, ((OMA.S_mo_146421.step μ)^[n] f) (C 0 ω) ∂P := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f
      rw [hstep n f, ih (OMA.S_mo_146421.step μ f), Function.iterate_succ_apply]
  have h0 : ∀ F : ℕ × ℕ → ENNReal, ∫⁻ ω, F (C 0 ω) ∂P = F (1, 1) := by
    intro F
    have hae : (fun ω => F (C 0 ω)) =ᵐ[P] fun _ => F (1, 1) :=
      hC0.mono (fun ω hω => congrArg F hω)
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hseq : ∀ n : ℕ, ((OMA.S_mo_146421.step μ)^[n] (g ∘ OMA.S_mo_146421.frac)) (1, 1) =
      ∫⁻ ω, g (OMA.S_mo_146421.frac (C n ω)) ∂P := by
    intro n
    calc ((OMA.S_mo_146421.step μ)^[n] (g ∘ OMA.S_mo_146421.frac)) (1, 1)
        = ∫⁻ ω, ((OMA.S_mo_146421.step μ)^[n] (g ∘ OMA.S_mo_146421.frac)) (C 0 ω) ∂P :=
          (h0 _).symm
      _ = ∫⁻ ω, (g ∘ OMA.S_mo_146421.frac) (C n ω) ∂P := (hit n _).symm
  have hDCT := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun n ω => g (OMA.S_mo_146421.frac (C n ω))) (f := fun ω => g (Z ω)) (fun _ => 1)
    (fun n => (measurable_of_countable (fun s : ℕ × ℕ => g (OMA.S_mo_146421.frac s))).comp (hC n))
    (fun _ => ae_of_all _ (fun _ => hg1 _))
    (by simp)
    (by
      filter_upwards [hZ] with ω hω
      exact (hg.tendsto _).comp hω)
  exact hDCT.congr (fun n => (hseq n).symm)
