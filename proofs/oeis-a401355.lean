import OMAStatements.S_oeis_a401355
import Mathlib

/-!
log₂(9/8) = log₂ 9 - log₂ 8 = log₂ 9 - 3. The partial denominators of the continued fraction of a
real x only depend on Int.fract x, which is unchanged by subtracting 3, while the integer part
drops by 3. By induction on the continuant recurrence, the continuants of log₂ 9 have the same
denominators as those of log₂(9/8) and numerators larger by 3 times the denominator.
-/

open GenContFract in
theorem OMA.solution : type_of% @OMA.S_oeis_a401355.main := by
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have p1 : Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) := by
    rw [Real.logb_div (by norm_num) (by norm_num), h8]
  have e : Real.logb 2 (9 / 8) = Real.logb 2 9 - 3 := p1.symm
  have hst1 : ∀ x : ℝ, IntFractPair.stream x 1 =
      if Int.fract x = 0 then none else some (IntFractPair.of (Int.fract x)⁻¹) := fun _ => rfl
  have hs : OMA.S_oeis_a401355.cf9.s = OMA.S_oeis_a401355.cf98.s := by
    show (GenContFract.of (Real.logb 2 9)).s = (GenContFract.of (Real.logb 2 (9 / 8))).s
    rw [e]
    apply Stream'.Seq.ext
    intro n
    cases n with
    | zero => rw [of_s_head_aux, of_s_head_aux, hst1, hst1, Int.fract_sub_ofNat]
    | succ m => rw [of_s_succ, of_s_succ, Int.fract_sub_ofNat]
  have hh : OMA.S_oeis_a401355.cf9.h = OMA.S_oeis_a401355.cf98.h + 3 := by
    show (GenContFract.of (Real.logb 2 9)).h = (GenContFract.of (Real.logb 2 (9 / 8))).h + 3
    rw [e, of_h_eq_floor, of_h_eq_floor, Int.floor_sub_ofNat, Int.cast_sub, Int.cast_ofNat,
      sub_add_cancel]
  have key : ∀ n : ℕ,
      ((OMA.S_oeis_a401355.cf9.contsAux n).b = (OMA.S_oeis_a401355.cf98.contsAux n).b ∧
        (OMA.S_oeis_a401355.cf9.contsAux n).a = (OMA.S_oeis_a401355.cf98.contsAux n).a +
          3 * (OMA.S_oeis_a401355.cf98.contsAux n).b) ∧
      ((OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b =
          (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).b ∧
        (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).a =
          (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).a +
            3 * (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).b) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
      · show (1 : ℝ) = 1 + 3 * 0
        norm_num
      · show OMA.S_oeis_a401355.cf9.h = OMA.S_oeis_a401355.cf98.h + 3 * 1
        rw [hh, mul_one]
    | succ k ih =>
      obtain ⟨⟨b1, a1⟩, ⟨b2, a2⟩⟩ := ih
      refine ⟨⟨b2, a2⟩, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl]
      rcases h : OMA.S_oeis_a401355.cf98.s.get? k with _ | gp
      · have h9 : OMA.S_oeis_a401355.cf9.s.get? k = none := by
          rw [hs]
          exact h
        rw [contsAux_stable_step_of_terminated (terminatedAt_iff_s_none.mpr h9),
          contsAux_stable_step_of_terminated (terminatedAt_iff_s_none.mpr h)]
        exact ⟨b2, a2⟩
      · have h9 : OMA.S_oeis_a401355.cf9.s.get? k = some gp := by
          rw [hs]
          exact h
        rw [contsAux_recurrence h9 rfl rfl, contsAux_recurrence h rfl rfl]
        constructor
        · show gp.b * (OMA.S_oeis_a401355.cf9.contsAux (k + 1)).b +
              gp.a * (OMA.S_oeis_a401355.cf9.contsAux k).b =
            gp.b * (OMA.S_oeis_a401355.cf98.contsAux (k + 1)).b +
              gp.a * (OMA.S_oeis_a401355.cf98.contsAux k).b
          rw [b1, b2]
        · show gp.b * (OMA.S_oeis_a401355.cf9.contsAux (k + 1)).a +
              gp.a * (OMA.S_oeis_a401355.cf9.contsAux k).a =
            gp.b * (OMA.S_oeis_a401355.cf98.contsAux (k + 1)).a +
              gp.a * (OMA.S_oeis_a401355.cf98.contsAux k).a +
              3 * (gp.b * (OMA.S_oeis_a401355.cf98.contsAux (k + 1)).b +
                gp.a * (OMA.S_oeis_a401355.cf98.contsAux k).b)
          rw [a1, a2]
          ring
  refine ⟨p1, ⟨hs, hh⟩, ?_, ?_⟩
  · intro n
    show (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).b =
      (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b
    exact (key (n + 1)).1.1.symm
  · intro n
    show ((OMA.S_oeis_a401355.cf9.contsAux (n + 1)).a -
        3 * (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b) /
          (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b =
      (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).a /
        (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).b
    obtain ⟨hb, ha⟩ := (key (n + 1)).1
    rw [ha, hb, add_sub_cancel_right]
