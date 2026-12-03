import OMAStatements.S_mo_250911
import Mathlib

/-!
Unfold the density, expand the empirical average into a sum, use the permutation symmetry of `f`
(via the measure preserving coordinate permutation `piCongrLeft` with a swap) to make every summand
equal to the first one, and slice the first summand along the first coordinate with
`piFinSuccAbove` and Tonelli.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hsym _
  set μ : Measure (OMA.S_mo_250911.Config d N) := OMA.S_mo_250911.configMeasure d N
  have hg : Measurable (fun ω : OMA.S_mo_250911.Config d N => OMA.S_mo_250911.empirical φ ω) := by
    unfold OMA.S_mo_250911.empirical
    exact (Finset.measurable_fun_sum (f := fun i (ω : OMA.S_mo_250911.Config d N) => φ (ω i)) _
      fun i _ => hφ.comp (measurable_pi_apply i)).const_mul _
  have hA : ∀ i : Fin (N + 1),
      Measurable (fun ω : OMA.S_mo_250911.Config d N => f ω * φ (ω i)) :=
    fun i => hf.mul (hφ.comp (measurable_pi_apply i))
  rw [lintegral_withDensity_eq_lintegral_mul μ hf hg]
  have step2 : ∫⁻ ω, ((f * fun ω => OMA.S_mo_250911.empirical φ ω :
      OMA.S_mo_250911.Config d N → ℝ≥0∞)) ω ∂μ
      = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), ∫⁻ ω, f ω * φ (ω i) ∂μ := by
    rw [← lintegral_finsetSum _ (fun i _ => hA i),
      ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hA i)]
    refine lintegral_congr fun ω => ?_
    show f ω * (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), φ (ω i))
      = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), f ω * φ (ω i)
    rw [mul_left_comm, Finset.mul_sum]
  have hsymA : ∀ i : Fin (N + 1),
      ∫⁻ ω, f ω * φ (ω i) ∂μ = ∫⁻ ω, f ω * φ (ω 0) ∂μ := by
    intro i
    have hT : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
          (Equiv.swap (0 : Fin (N + 1)) i)) μ μ :=
      measurePreserving_piCongrLeft
        (fun _ : Fin (N + 1) => (volume : Measure (OMA.S_mo_250911.Phase d)))
        (Equiv.swap (0 : Fin (N + 1)) i)
    have hTω : ∀ ω : OMA.S_mo_250911.Config d N,
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
          (Equiv.swap (0 : Fin (N + 1)) i)) ω = ω ∘ (Equiv.swap (0 : Fin (N + 1)) i).symm := by
      intro ω
      funext j
      have h := Equiv.piCongrLeft_apply_apply
        (P := fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
        (e := Equiv.swap (0 : Fin (N + 1)) i) ω ((Equiv.swap (0 : Fin (N + 1)) i).symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h
    have key := hT.lintegral_comp_emb
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
          (Equiv.swap (0 : Fin (N + 1)) i)).measurableEmbedding (fun ω => f ω * φ (ω i))
    refine Eq.trans key.symm (lintegral_congr fun ω => ?_)
    show f ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
          (Equiv.swap (0 : Fin (N + 1)) i)) ω)
      * φ ((MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d)
          (Equiv.swap (0 : Fin (N + 1)) i)) ω i) = f ω * φ (ω 0)
    rw [hTω, hsym, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  rw [step2, Finset.sum_congr rfl fun i _ => hsymA i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr N.succ_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => OMA.S_mo_250911.Phase d) 0
  have he : MeasurePreserving e μ ((volume : Measure (OMA.S_mo_250911.Phase d)).prod
      (Measure.pi fun _ : Fin N => (volume : Measure (OMA.S_mo_250911.Phase d)))) :=
    measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) => (volume : Measure (OMA.S_mo_250911.Phase d))) 0
  have hG : Measurable (fun p : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) =>
      f (e.symm p) * φ p.1) :=
    (hf.comp e.symm.measurable).mul (hφ.comp measurable_fst)
  have key := he.lintegral_comp_emb e.measurableEmbedding
    (fun p : OMA.S_mo_250911.Phase d × (Fin N → OMA.S_mo_250911.Phase d) => f (e.symm p) * φ p.1)
  refine Eq.trans ?_ (key.trans ((lintegral_prod _ hG.aemeasurable).trans
    (lintegral_congr fun z => ?_)))
  · refine lintegral_congr fun ω => ?_
    show f ω * φ (ω 0) = f (e.symm (e ω)) * φ (e ω).1
    rw [e.symm_apply_apply]
    rfl
  · have hc : ∀ rest : Fin N → OMA.S_mo_250911.Phase d, e.symm (z, rest) = Fin.cons z rest :=
      fun rest => Fin.insertNth_zero' z rest
    have hm : Measurable (fun rest : Fin N → OMA.S_mo_250911.Phase d => f (e.symm (z, rest))) :=
      hf.comp (e.symm.measurable.comp measurable_prodMk_left)
    show ∫⁻ rest, f (e.symm (z, rest)) * φ z
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (OMA.S_mo_250911.Phase d)))
      = φ z * ∫⁻ rest, f (Fin.cons z rest)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (OMA.S_mo_250911.Phase d)))
    rw [lintegral_mul_const _ hm, mul_comm]
    simp only [hc]
