import OMAStatements.S_mo_224470
import Mathlib

/-!
Integrate the derivative of the product of the solution and its derivative.
For reflection, glue the derivatives on the two closed half-lines at zero
using the vanishing Neumann data.
-/

open MeasureTheory intervalIntegral Set in
theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  intro L f u v w hL hw hu hv h0 h1 he
  constructor
  · have H : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL.le
    have cu : ContinuousOn u (Icc 0 L) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have cv : ContinuousOn v (Icc 0 L) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
    have int (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 L)) :
        IntervalIntegrable g volume 0 L :=
      ContinuousOn.intervalIntegrable (by rw [H]; exact hg)
    have iw := int (fun x => w x ^ 2) (hw.pow 2)
    have iv := int (fun x => v x ^ 2) (cv.pow 2)
    have iu := int (fun x => u x ^ 2) (cu.pow 2)
    have ip := int (fun x => w x * u x) (hw.mul cu)
    have hp : (∫ x in (0 : ℝ)..L, w x * u x + v x ^ 2) = 0 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t => v t * u t)
          (w x * u x + v x ^ 2) x := by
        rw [H]
        intro x hx
        rw [sq]
        exact (hv x hx).mul (hu x hx)
      rw [integral_eq_sub_of_hasDerivAt hd (ip.add iv), h0, h1]
      ring
    rw [integral_add ip iv] at hp
    have hf : (∫ x in (0 : ℝ)..L, f x ^ 2) =
        ∫ x in (0 : ℝ)..L, w x ^ 2 - 2 * (w x * u x) + u x ^ 2 := by
      apply integral_congr
      rw [H]
      intro x hx
      dsimp
      rw [← he x hx]
      ring
    have ic := int (fun x => 2 * (w x * u x)) (continuousOn_const.mul (hw.mul cu))
    have isub : IntervalIntegrable (fun x => w x ^ 2 - 2 * (w x * u x)) volume 0 L :=
      iw.sub ic
    rw [hf, integral_add isub iu, integral_sub iw ic, intervalIntegral.integral_const_mul]
    linarith
  · dsimp only
    intro x hx
    have ha : |x| ∈ Icc 0 L := ⟨abs_nonneg _, (abs_lt.mpr hx).le⟩
    refine ⟨?_, ?_, he _ ha⟩
    · have hp : 0 ≤ x → HasDerivWithinAt (fun t => u |t|) (if 0 ≤ x then v x else -v (-x))
          (Ici 0) x := by
        intro h
        rw [if_pos h]
        rw [abs_of_nonneg h] at ha
        exact (hu x ha).hasDerivWithinAt.congr (fun t ht => by rw [abs_of_nonneg ht])
          (by rw [abs_of_nonneg h])
      have hn : x ≤ 0 → HasDerivWithinAt (fun t => u |t|) (if 0 ≤ x then v x else -v (-x))
          (Iic 0) x := by
        intro h
        rw [abs_of_nonpos h] at ha
        have e : (if 0 ≤ x then v x else -v (-x)) = -v (-x) := by
          rcases h.eq_or_lt with rfl | hl
          · simp [h0]
          · rw [if_neg (not_le.mpr hl)]
        rw [e]
        have d : HasDerivAt (fun t => u (-t)) (-v (-x)) x := by
          simpa using! (hu (-x) ha).scomp x (hasDerivAt_id' x).neg
        exact d.hasDerivWithinAt.congr (fun t ht => by rw [abs_of_nonpos ht])
          (by rw [abs_of_nonpos h])
      rcases lt_trichotomy x 0 with h | h | h
      · exact (hn h.le).hasDerivAt (Iic_mem_nhds h)
      · subst x
        exact ((hn le_rfl).union (hp le_rfl)).hasDerivAt (by simp)
      · exact (hp h.le).hasDerivAt (Ici_mem_nhds h)
    · have hp : 0 ≤ x → HasDerivWithinAt (fun t => if 0 ≤ t then v t else -v (-t))
          (w |x|) (Ici 0) x := by
        intro h
        rw [abs_of_nonneg h] at ha ⊢
        exact (hv x ha).hasDerivWithinAt.congr (fun t ht => if_pos ht) (if_pos h)
      have e (t : ℝ) (ht : t ≤ 0) : (if 0 ≤ t then v t else -v (-t)) = -v (-t) := by
        rcases ht.eq_or_lt with rfl | hl
        · simp [h0]
        · rw [if_neg (not_le.mpr hl)]
      have hn : x ≤ 0 → HasDerivWithinAt (fun t => if 0 ≤ t then v t else -v (-t))
          (w |x|) (Iic 0) x := by
        intro h
        rw [abs_of_nonpos h] at ha ⊢
        have d : HasDerivAt (fun t => -v (-t)) (w (-x)) x := by
          simpa using! ((hv (-x) ha).scomp x (hasDerivAt_id' x).neg).neg
        exact d.hasDerivWithinAt.congr (fun t ht => e t ht) (e x h)
      rcases lt_trichotomy x 0 with h | h | h
      · exact (hn h.le).hasDerivAt (Iic_mem_nhds h)
      · subst x
        exact ((hn le_rfl).union (hp le_rfl)).hasDerivAt (by simp)
      · exact (hp h.le).hasDerivAt (Ici_mem_nhds h)
