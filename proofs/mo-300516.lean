import OMAStatements.S_mo_300516
import Mathlib

/-!
Antilinearity cancels conjugation in the first slot.
Involutivity gives symmetry and lets us test against the image vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_300516.main := by
  intro V _ _ a hadd hsm hinv hinner β
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c v u w
    simp [β, hadd, hsm, inner_add_left, inner_smul_left]
  · intro c v w u
    exact ⟨inner_add_right _ _ _, inner_smul_right _ _ _⟩
  · intro v w
    simpa only [hinv] using hinner v (a w)
  · intro v h
    have hz : a v = 0 := inner_self_eq_zero.mp (h (a v))
    have h0 : a 0 = 0 := by simpa using hsm 0 v
    exact (hinv v).symm.trans (by rw [hz, h0])
  · intro A B _ _ _ _ J p
    apply Prod.ext <;> simp [J, smul_smul, Complex.I_mul_I]
