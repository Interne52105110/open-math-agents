import OMAStatements.S_mo_264796
import Mathlib

/-!
On the diagonal each summand is a positive weight times a square.
Glue the two derivatives of the negative-part energy at zero.
Its integral decreases from zero, so continuity excludes any negative value.
-/

open OMA.S_mo_264796 in
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_264796.main := by
  have hn (s : ℝ) : 0 ≤ negPartSq s := by
    unfold negPartSq
    split <;> positivity
  have hz (s : ℝ) : negPartSq s = 0 ↔ 0 ≤ s := by
    unfold negPartSq
    split
    · constructor
      · intro h
        nlinarith
      · intro h
        have : s = 0 := by linarith
        rw [this]
        norm_num
    · exact iff_of_true rfl (by linarith)
  have hd (s : ℝ) : HasDerivAt negPartSq (if s ≤ 0 then s else 0) s := by
    have left (h : s ≤ 0) : HasDerivWithinAt negPartSq s (Iic 0) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have hsq := ((hasDerivAt_id' s).pow 2).div_const 2
        rw [show (↑(2 : ℕ) * s ^ (2 - 1) * 1 / 2 : ℝ) = s by norm_num] at hsq
        exact hsq
      exact hp.hasDerivWithinAt.congr (fun _ hx => if_pos hx) (if_pos h)
    have right (h : 0 ≤ s) : HasDerivWithinAt negPartSq 0 (Ici 0) s :=
      (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx => (hz x).mpr hx) ((hz s).mpr h)
    rcases lt_trichotomy s 0 with h | h | h
    · rw [if_pos h.le]
      exact (left h.le).hasDerivAt (Iic_mem_nhds h)
    · subst s
      rw [if_pos le_rfl]
      apply ((left le_rfl).union (right le_rfl)).hasDerivAt
      rw [Iic_union_Ici]
      exact Filter.univ_mem
    · rw [if_neg h.not_ge]
      exact (right h.le).hasDerivAt (Ici_mem_nhds h)
  refine ⟨?_, fun s => ⟨hn s, hz s, hd s⟩, ?_⟩
  · intro X lam φ t x
    have hp (i : ℕ) : 0 ≤ Real.exp (-lam i * t) * φ i x * φ i x := by
      rw [mul_assoc, ← sq]
      positivity
    refine ⟨tsum_nonneg hp, ?_⟩
    rintro hs ⟨i, hi⟩
    apply hs.tsum_pos hp i
    rw [mul_assoc, ← sq]
    positivity
  · intro L T u D hL hT hu h0 hD hder t ht x hx
    let E (s : ℝ) := ∫ y in (0 : ℝ)..L, negPartSq (u s y)
    have ha : AntitoneOn E (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        exact (hder s (interior_subset hs)).deriv.trans_le (neg_nonpos.mpr (hD s (interior_subset hs)))
    have he : E 0 = 0 := by
      calc
        E 0 = ∫ _y in (0 : ℝ)..L, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hL.le]
          exact fun y hy => (hz _).mpr (h0 y hy)
        _ = 0 := by simp
    by_contra h
    have hc : Continuous negPartSq := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    have hp : 0 < E t := intervalIntegral.integral_pos hL (hc.comp_continuousOn (hu t ht))
      (fun _ _ => hn _) ⟨x, hx, lt_of_le_of_ne (hn _) (Ne.symm (mt (hz _).mp h))⟩
    exact hp.not_ge ((ha ⟨le_rfl, hT⟩ ht ht.1).trans_eq he)
