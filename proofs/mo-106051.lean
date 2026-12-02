import OMAStatements.S_mo_106051
import Mathlib

/-!
On the standard Gaussian space take X z = μ + s z, Y₁ z = μ + t z, Y₂ z = μ - t z.
Then {μ < max X Y₁} = Ioi 0, of probability 1 - γ (Iic 0) < 1, while {μ < max X Y₂} = {0}ᶜ,
of probability 1 since the Gaussian has no atoms.
-/

open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_106051.main := by
  intro μ s t hs ht _
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hlaw : ∀ (c : ℝ) (v : ℝ≥0), (v : ℝ) = c ^ 2 →
      HasLaw (fun z => μ + c * z) (gaussianReal μ v) (gaussianReal 0 1) := by
    intro c v hv
    have h := gaussianReal_const_add (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c) μ
    simp at h
    convert h using 2
    exact NNReal.eq hv
  refine ⟨fun z => μ + s * z, fun z => μ + t * z, fun z => μ + (-(t : ℝ)) * z,
    hlaw _ _ (by simp), hlaw _ _ (by simp), hlaw _ _ (by simp), ?_⟩
  show gaussianReal 0 1 {z | μ < max (μ + s * z) (μ + t * z)} <
    gaussianReal 0 1 {z | μ < max (μ + s * z) (μ + (-(t : ℝ)) * z)}
  have e1 : {z : ℝ | μ < max (μ + s * z) (μ + t * z)} = Set.Ioi 0 := by
    ext z
    change μ < max _ _ ↔ 0 < z
    rw [lt_max_iff]
    constructor
    · rintro (h | h) <;> nlinarith
    · intro h
      left
      nlinarith
  have e2 : {z : ℝ | μ < max (μ + s * z) (μ + (-(t : ℝ)) * z)} = {0}ᶜ := by
    ext z
    change μ < max _ _ ↔ z ≠ 0
    rw [lt_max_iff]
    constructor
    · rintro (h | h) rfl <;> simp at h
    · intro hz
      rcases lt_or_gt_of_ne hz with h | h
      · right
        nlinarith
      · left
        nlinarith
  rw [e1, e2, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    prob_compl_eq_one_sub (measurableSet_singleton 0)]
  have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have h1 : gaussianReal 0 1 (Set.Iic (0 : ℝ)) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp at this
  rw [h0, tsub_zero]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h1
