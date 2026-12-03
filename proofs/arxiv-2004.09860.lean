import OMAStatements.S_arxiv_2004_09860
import Mathlib

/-!
The identity is pure algebra. For the inequality, S is Lipschitz hence absolutely continuous, so
deriv S is interval integrable and integrates to the increments of S, and deriv S is nonnegative
since S is monotone. With p the new capillary pressure, E p - E old is the integral of z * S'(z)
from old to p, and the difference with p * (S p - S old) is the integral of (z - p) * S'(z), whose
sign makes it nonpositive whatever the order of old and p.
-/

open intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hmono hlip _ old a b dt hdt
  dsimp only
  refine ⟨by ring, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a - b := ⟨_, rfl⟩
  rw [← hp]
  have hd : ∀ z, 0 ≤ deriv S z := fun _ => hmono.deriv_nonneg
  have hac : ∀ x y, AbsolutelyContinuousOnInterval S x y := fun _ _ =>
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hint : ∀ x y, IntervalIntegrable (deriv S) MeasureTheory.volume x y := fun x y =>
    (hac x y).intervalIntegrable_deriv
  have hgi : ∀ x y, IntervalIntegrable (fun z => z * deriv S z) MeasureTheory.volume x y :=
    fun x y => (hint x y).continuousOn_mul continuousOn_id
  have key : OMA.S_arxiv_2004_09860.capillaryEnergy S p -
      OMA.S_arxiv_2004_09860.capillaryEnergy S old ≤ p * (S p - S old) := by
    unfold OMA.S_arxiv_2004_09860.capillaryEnergy
    rw [integral_interval_sub_left (hgi 0 p) (hgi 0 old), ← (hac old p).integral_deriv_eq_sub,
      ← integral_const_mul, ← sub_nonpos, ← integral_sub (hgi old p) ((hint old p).const_mul p)]
    rcases le_total old p with h | h
    · rw [← neg_nonneg, ← integral_neg]
      exact integral_nonneg h (fun z hz => by
        nlinarith [mul_nonneg (sub_nonneg.2 hz.2) (hd z)])
    · rw [integral_symm, neg_nonpos]
      exact integral_nonneg h (fun z hz => by
        nlinarith [mul_nonneg (sub_nonneg.2 hz.1) (hd z)])
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right key hdt.le
