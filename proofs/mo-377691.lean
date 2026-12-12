import OMAStatements.S_mo_377691
import Mathlib

/-!
Conjugation and negation are continuous involutions. A fixed point would
have zero circle coordinate, contradicting its unit norm.
-/

open OMA.S_mo_377691 in
theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    fun_prop
  · rintro ⟨z, x⟩
    simp [doldInvolution]
  · intro p h
    have e : -p.2.val = p.2.val := congrArg (fun q => q.2.val) h
    have hz : p.2.val = 0 := by
      apply (mul_eq_zero.mp (show (2 : ℂ) * p.2.val = 0 by linear_combination -e )).resolve_left
      norm_num
    have hn := p.2.property
    simp [hz] at hn
  · intro c z x
    funext i
    simp [doldInvolution]
