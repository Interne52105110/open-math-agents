import OMAStatements.S_mo_205953
import Mathlib

/-!
The map n ↦ 2n³+1 is strictly monotone on ℕ, hence injective (so the image of range (t+1)
has t+1 elements) and order-reflecting (which gives the iff).
-/

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hm : StrictMono (fun n : ℕ => 2*n^3+1) := by
    intro a b h
    have := Nat.pow_left_strictMono (n := 3) (by norm_num) h
    simp only at this ⊢
    omega
  refine ⟨?_, fun n => hm.le_iff_le⟩
  rw [OMA.S_mo_205953.values, Finset.card_image_of_injective _ hm.injective, Finset.card_range]
