import OMAStatements.S_mo_473190
import Mathlib

/-!
The squares [0,1]^2 and the rectangle [0,2] x [0,1/2] are Delzant and have area 1. An integral affine
map sending the first onto the second maps the corners (0,0), (1,0), (0,1) into the strip of height 1/2,
so the integer coefficients c and d of its second row lie strictly between -1 and 1, hence vanish. Then
every image point has second coordinate z.2, which cannot cover both (0,0) and (0,1/2).
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_473190.main := by
  have hd : ∀ w h : ℝ, 0 < w → 0 < h → OMA.S_mo_473190.delzantRectangle w h := by
    intro w h hw hh
    unfold OMA.S_mo_473190.delzantRectangle
    refine ⟨hw, hh, fun ux uy => ?_⟩
    cases ux <;> cases uy <;> simp [OMA.S_mo_473190.inward]
  refine ⟨1, 1, 2, 1 / 2, hd 1 1 one_pos one_pos, hd 2 (1 / 2) two_pos (by norm_num), ?_, ?_⟩
  · unfold OMA.S_mo_473190.rectangle
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul zero_le_one, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  · rintro ⟨a, b, c, d, z, -, hEq⟩
    have himg : ∀ p ∈ OMA.S_mo_473190.rectangle 1 1,
        OMA.S_mo_473190.intAffine a b c d z p ∈ OMA.S_mo_473190.rectangle 2 (1 / 2) :=
      fun p hp => hEq ▸ mem_image_of_mem _ hp
    have snd : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        0 ≤ (c : ℝ) * x + d * y + z.2 ∧ (c : ℝ) * x + d * y + z.2 ≤ 1 / 2 :=
      fun x y h1 h2 h3 h4 => mem_Icc.mp (mem_prod.mp
        (himg _ (mk_mem_prod (mem_Icc.mpr ⟨h1, h2⟩) (mem_Icc.mpr ⟨h3, h4⟩)))).2
    have s00 := snd 0 0 le_rfl zero_le_one le_rfl zero_le_one
    have s10 := snd 1 0 zero_le_one le_rfl le_rfl zero_le_one
    have s01 := snd 0 1 le_rfl zero_le_one zero_le_one le_rfl
    have hc1 : (c : ℝ) < 1 := by linarith [s00.1, s10.2]
    have hc2 : (-1 : ℝ) < c := by linarith [s00.2, s10.1]
    have hd1 : (d : ℝ) < 1 := by linarith [s00.1, s01.2]
    have hd2 : (-1 : ℝ) < d := by linarith [s00.2, s01.1]
    have hc : c = 0 := by
      have e1 : c < 1 := by exact_mod_cast hc1
      have e2 : -1 < c := by exact_mod_cast hc2
      omega
    have hd0 : d = 0 := by
      have e1 : d < 1 := by exact_mod_cast hd1
      have e2 : -1 < d := by exact_mod_cast hd2
      omega
    have pre : ∀ q ∈ OMA.S_mo_473190.rectangle 2 (1 / 2), z.2 = q.2 := by
      intro q hq
      rw [← hEq] at hq
      obtain ⟨p, -, hp⟩ := hq
      have e : (c : ℝ) * p.1 + d * p.2 + z.2 = q.2 := congrArg Prod.snd hp
      rw [hc, hd0, Int.cast_zero] at e
      linarith
    have q0 := pre (0, 0) (mk_mem_prod (mem_Icc.mpr ⟨le_rfl, zero_le_two⟩)
      (mem_Icc.mpr ⟨le_rfl, by norm_num⟩))
    have q1 := pre (0, 1 / 2) (mk_mem_prod (mem_Icc.mpr ⟨le_rfl, zero_le_two⟩)
      (mem_Icc.mpr ⟨by norm_num, le_rfl⟩))
    norm_num at q0 q1
    linarith
