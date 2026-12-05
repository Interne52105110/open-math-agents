import OMAStatements.S_mo_334247
import Mathlib

/-!
First reading: `p = x`, `q = y - x`, with leading terms `x` and `-x` (both of `(1,-1)`-degree `1`),
Jacobian `1`; the remainders are `0` and `y` (degree `-1`).
Second reading: `p = x + 1`, `q = y`, with leading terms `x` (degree `1`) and `y` (degree `-1`),
Jacobian `1`; the remainders are `1` (degree `0`) and `0`.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  have hX : ∀ i : Fin 2,
      (X i : MvPolynomial (Fin 2) k) = monomial (Finsupp.single i 1) 1 := fun _ => rfl
  have w0 : OMA.S_mo_334247.wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by
    simp [OMA.S_mo_334247.wdeg]
  have w1 : OMA.S_mo_334247.wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by
    simp [OMA.S_mo_334247.wdeg]
  have w00 : OMA.S_mo_334247.wdeg 0 = 0 := by
    simp [OMA.S_mo_334247.wdeg]
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ⟨1, one_ne_zero, by simp⟩, ?_, ?_, ?_,
      ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩,
      ⟨Finsupp.single 0 1, -1, neg_ne_zero.mpr one_ne_zero, by rw [hX, map_neg]⟩,
      add_neg_cancel _⟩
    · intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    · refine ⟨X_ne_zero 0, ?_, ?_⟩
      · intro s hs
        rw [support_X, Finset.mem_singleton] at hs
        rw [hs, w0]
      · intro s hs
        rw [sub_self, support_zero] at hs
        exact absurd hs (Finset.notMem_empty s)
    · refine ⟨neg_ne_zero.mpr (X_ne_zero 0), ?_, ?_⟩
      · intro s hs
        rw [support_neg, support_X, Finset.mem_singleton] at hs
        rw [hs, w0]
      · intro s hs
        rw [sub_neg_eq_add, sub_add_cancel, support_X, Finset.mem_singleton] at hs
        rw [hs, w1]
        norm_num
  · refine ⟨X 0 + 1, X 1, X 0, X 1, 1, -1, ⟨1, one_ne_zero, by simp⟩, ?_, ?_, ?_,
      ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩,
      ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩, by norm_num⟩
    · intro h
      have h2 := congrArg Prod.fst h
      simp at h2
    · refine ⟨X_ne_zero 0, ?_, ?_⟩
      · intro s hs
        rw [support_X, Finset.mem_singleton] at hs
        rw [hs, w0]
      · intro s hs
        rw [add_sub_cancel_left, support_one, Finset.mem_singleton] at hs
        rw [hs, w00]
        norm_num
    · refine ⟨X_ne_zero 1, ?_, ?_⟩
      · intro s hs
        rw [support_X, Finset.mem_singleton] at hs
        rw [hs, w1]
      · intro s hs
        rw [sub_self, support_zero] at hs
        exact absurd hs (Finset.notMem_empty s)
