import OMAStatements.S_mo_392204
import Mathlib

/-!
If the exponents differ, choose the scale so their power ratio is
one larger than the permitted bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392204.main := by
  intro d a ha had
  have hd : 0 < d + 2 - a := by linarith
  refine ⟨fun b => by constructor <;> intro h <;> linarith, hd, ?_, ?_⟩
  · intro M C g hm hc h
    rw [eq_div_iff hd.ne']
    by_contra hn
    let b := -(d + 2 - a) * -g
    have hn' : d - b ≠ 0 := by
      unfold b
      intro he
      apply hn
      linarith
    let x := C / M + 1
    have hx : 0 < x := by unfold x; positivity
    let t := x ^ (d - b)⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos hx _
    have hb : t ^ d * M ≤ C * t ^ b := by
      unfold b
      rw [Real.rpow_mul ht.le]
      exact h t ht
    have hl : t ^ (d - b) * M ≤ C := by
      rw [Real.rpow_sub ht, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos ht b)]
      exact hb
    unfold t at hl
    rw [Real.rpow_inv_rpow hx.le hn'] at hl
    unfold x at hl
    rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at hl
    linarith
  · intro he
    rw [he, add_sub_cancel_right, div_self (by linarith : d ≠ 0)]
