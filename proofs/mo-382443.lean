import OMAStatements.S_mo_382443
import Mathlib

/-!
Sandwich the ball between half-open and closed boxes with identical volume.
Strict lower bounds avoid the extra constraint on the coordinate faces.
-/

open OMA.S_mo_382443 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r _ _ hr
  have formula : ∀ (c : coordinateDomain k) (t : ℝ), 0 < t →
      thurstonMeasure k scale (ball k c t) =
      scale * ENNReal.ofReal (2*t)^k *
        ∏ i : Fin k, ENNReal.ofReal (t + min t (c.val (Sum.inl i))) := by
    intro c t ht
    let l : Coordinates k := Sum.elim (fun i => max 0 (c.val (.inl i) - t))
      (fun i => c.val (.inr i) - t)
    let u : Coordinates k := fun i => c.val i + t
    let A := Set.univ.pi (fun i => Set.Ioc (l i) (u i))
    let B := Set.univ.pi (fun i => Set.Icc (l i) (u i))
    have ha : A ⊆ ball k c t := by
      intro x hx
      constructor
      · intro i
        have h : max 0 (c.val (.inl i) - t) < x (.inl i) :=
          (hx (.inl i) (Set.mem_univ _)).1
        exact ⟨(max_lt_iff.mp h).1.le, fun e => ((max_lt_iff.mp h).1.ne' e).elim⟩
      · refine (pi_norm_le_iff_of_nonneg ht.le).mpr fun i => ?_
        have h : x i ∈ Set.Ioc (l i) (u i) := hx i (Set.mem_univ _)
        have hl : c.val i - t ≤ l i := by
          cases i with
          | inl j => exact le_max_right _ _
          | inr j => exact le_rfl
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        unfold u at h
        constructor <;> linarith [h.1, h.2]
    have hb : ball k c t ⊆ B := by
      intro x hx i _
      have h := (pi_norm_le_iff_of_nonneg ht.le).mp hx.2 i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
      refine ⟨?_, by unfold u; linarith⟩
      cases i with
      | inl j => exact max_le (hx.1 j).1 (by linarith)
      | inr j => change c.val (.inr j) - t ≤ _; linarith
    have hm : MeasurableSet A := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
    have hvol : volume A = volume B := by
      simp only [A, B, volume_pi_pi, Real.volume_Ioc, Real.volume_Icc]
    have he : volume.restrict (coordinateDomain k) (ball k c t) = volume B := by
      refine le_antisymm (le_trans (Measure.restrict_le_self _) (measure_mono hb)) ?_
      rw [← hvol]
      have hs : A ⊆ coordinateDomain k := fun _ h => (ha h).1
      refine le_trans (le_of_eq ?_) (measure_mono ha)
      rw [Measure.restrict_apply hm, Set.inter_eq_left.mpr hs]
    rw [thurstonMeasure, Measure.smul_apply, smul_eq_mul, he]
    have hh : ∀ x : ℝ, x + t - max 0 (x - t) = t + min t x := by
      intro x
      rcases le_total x t with h | h
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
      · rw [max_eq_right (by linarith), min_eq_left h]; ring
    simp only [B, volume_pi_pi, Real.volume_Icc, Fintype.prod_sum_type, l, u,
      Sum.elim_inl, Sum.elim_inr, hh, show ∀ x : ℝ, x+t-(x-t) = 2*t by intro x; ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ac_rfl
  refine ⟨formula center r hr, ?_⟩
  rw [formula center r hr, formula (zeroCenter k) 1 one_pos]
  simp [zeroCenter, ENNReal.ofReal_mul, mul_pow, mul_assoc]