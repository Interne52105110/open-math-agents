import OMAStatements.S_mo_59432
import Mathlib

/-!
Cauchy–Davenport gives the lower bound. On inserting a new element a,
every new sum is a translate by a of an element of the enlarged set.
Thus the number of sums increases by at most the new cardinality.
-/

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · rw [two_mul]
    exact cauchy_davenport_of_isMulTorsionFree (G := Multiplicative ℤ)
      (s := A) (t := A) hA hA
  clear hA
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : insert a s + insert a s ⊆
        (s + s) ∪ (insert a s).image (fun x => a + x) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_insert_of_mem hxs, add_comm _ _⟩)
      exact Finset.mem_union_left _ (Finset.add_mem_add hxs hys)
    have h := (Finset.card_le_card hs).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    rw [Finset.card_insert_of_notMem ha] at h ⊢
    nlinarith
