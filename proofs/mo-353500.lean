import OMAStatements.S_mo_353500
import Mathlib

/-!
Compute both coordinates. The Peiffer identity moves the second horizontal factor through the first vertical factor.
-/

open OMA.S_mo_353500 in
theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α he hp
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [tgt, he, mul_assoc]
  · intro x y
    ext <;> simp [idMor]
  · intro g
    simp [idMor, src, tgt]
  · intro a b c
    simp [vcomp, mul_assoc]
  · rintro ⟨x, y⟩
    simp [vcomp, idMor, src, tgt, vinv]
  · intro a b c d h _
    change b.right = τ a.left * a.right at h
    apply SemidirectProduct.ext
    · simp [vcomp, h, hp, mul_assoc]
    · rfl
