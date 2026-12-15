import OMAStatements.S_mo_122724
import Mathlib

/-!
Complementary indices have equal parity. Reflect the finite sum to obtain symmetry,
then cancel pairs of signs in each transformation.
-/

open OMA.S_mo_122724 in
theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  have parity (d m : ℕ) (h : m ≤ 2*d) : signPow (2*d-m) = signPow m := by
    unfold signPow
    split_ifs <;> omega
  have signs (m : ℕ) : signPow m = 1 ∨ signPow m = -1 := by
    unfold signPow
    split <;> simp
  have sums (F : ℕ → ℤ) (w : ℕ) :
      sumUpTo F w = ∑ i ∈ Finset.range (w+1), F i := by
    induction w with
    | zero => simp [sumUpTo]
    | succ w ih => rw [sumUpTo, Finset.sum_range_succ, ih]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d p m
    by_cases h : m ≤ 2*d
    · have h' : 2*d-m ≤ 2*d := by omega
      rcases signs m with e|e <;>
        simp [actS, actConj, h, h', Nat.sub_sub_self h, parity d m h, e]
    · rcases signs m with e|e <;> simp [h, actS, actConj, e]
  · intro d p m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold evenPart oddPart
      ring
    · rcases signs m with e|e <;> simp [actConj, evenPart, e]
    · rcases signs m with e|e <;> simp [actConj, oddPart, e]
    · intro h
      simp [evenPart, actConj, signPow, h]
    · intro h
      simp [oddPart, actConj, signPow, h]
    · intro hp
      specialize hp m
      by_cases h : m ≤ 2*d
      · simp only [evenPart, oddPart, actConj, actS, if_pos h, parity d m h] at *
        rcases signs m with e|e <;> rw [e] at hp ⊢ <;> simp at hp ⊢ <;> omega
      · simp [actS, h] at hp
        simp [evenPart, oddPart, actConj, actS, h, hp]
  · intro d p q
    have sym : periodPairing (2*d) p q = periodPairing (2*d) q p := by
      unfold periodPairing
      rw [sums, sums, ← Finset.sum_range_reflect _ (2*d+1)]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [Nat.add_sub_cancel, parity d i h, Nat.sub_sub_self h]
      ring
    have inv : periodPairing (2*d) (actConj p) (actConj q) = periodPairing (2*d) p q := by
      unfold periodPairing
      rw [sums,sums]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rcases signs i with e|e <;> simp [actConj, parity d i h, e]
    refine ⟨sym, ?_, inv, ?_⟩
    · rw [sym]
      unfold periodPairing
      rw [sums,sums]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have h' : 2*d-i ≤ 2*d := by omega
      simp only [actS, if_pos h, if_pos h', Nat.sub_sub_self h, parity d i h]
      rcases signs i with e|e <;> rw [e] <;> ring
    · intro hp hq
      unfold periodPairing at inv ⊢
      rw [sums,sums] at inv
      simp only [hp,hq,mul_neg,Finset.sum_neg_distrib] at inv
      rw [sums]
      omega
  · intro w a b p q
    unfold periodPairing
    rw [sums,sums,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro d p
    have h : d ≤ 2*d := by omega
    have e : 2*d-d = d := by omega
    constructor <;> intro hd <;> simp [actS,h,e,signPow,hd]
