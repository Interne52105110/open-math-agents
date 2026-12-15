import OMAStatements.S_mo_221745
import Mathlib

/-!
Induct by halving to isolate the odd factor. Reduce arithmetic modulo two
and verify the remaining finite matrix identities by computation.
-/

open OMA.S_mo_221745 in
theorem OMA.solution : type_of% @OMA.S_mo_221745.main := by
  have fac (n : ℕ) (hn : 1 ≤ n) :
      2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 ∧
        ∀ v m : ℕ, 2 ^ v * m = n → m % 2 = 1 → v = v2Nat n ∧ m = oddPartNat n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [v2Nat, oddPartNat]
      by_cases h : n = 0 ∨ n % 2 = 1
      · simp only [dif_pos h, pow_zero, one_mul, true_and]
        refine ⟨by omega, ?_⟩
        intro v m he hm
        cases v with
        | zero => simp_all
        | succ v =>
          rw [pow_succ', mul_assoc] at he
          omega
      · simp only [dif_neg h]
        obtain ⟨he,ho,hu⟩ := ih (n/2) (by omega) (by omega)
        refine ⟨?_, ho, ?_⟩
        · rw [pow_add, pow_one, mul_assoc, he]
          omega
        · intro v m hv hm
          cases v with
          | zero => simp only [pow_zero, one_mul] at hv; omega
          | succ v =>
            rw [pow_succ', mul_assoc] at hv
            have := hu v m (by omega) hm
            omega
  have maps (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
      l.map (fun a => 2 ^ v2Nat a * oddPartNat a) = l := by
    exact List.map_congr_left (g := id) (fun a ha => (fac a (hl a ha)).1) |>.trans (List.map_id _)
  have plus (x y : ℤ) : redInt2 (x+y) = xor (redInt2 x) (redInt2 y) := by
    unfold redInt2
    rw [Int.add_emod]
    have a : x%2 = 0 ∨ x%2 = 1 := by omega
    have b : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> decide
  have times (x y : ℤ) : redInt2 (x*y) = (redInt2 x && redInt2 y) := by
    unfold redInt2
    rw [Int.mul_emod]
    have a : x%2 = 0 ∨ x%2 = 1 := by omega
    have b : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> decide
  have small : ∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id := by decide +kernel
  refine ⟨⟨fac, ?_⟩, ⟨rfl, ?_, ?_, ?_⟩, small, ?_⟩
  · intro l r hl hr h
    rw [maps l hl, maps r hr, h]
  · intro A B
    simp only [redMat2, mat2ZMul, mat2F2Mul, plus, times]
  · intro A
    have sub (x y : ℤ) : redInt2 (x-y) = redInt2 (x+y) := by
      unfold redInt2
      rw [show (x-y)%2 = (x+y)%2 by omega]
    simp [redMat2, mat2F2Tr, mat2F2Det, mat2ZTr, mat2ZDet, sub, plus, times]
  · decide +kernel
  · intro G mul f hom det
    refine ⟨fun h => ⟨fun g => (small _ (det g)).1 (h g), ?_⟩,
      fun g => (small _ (det g)).2.1⟩
    intro g k
    have comm : ∀ A B : Mat2F2, mat2F2Det A = true → mat2F2Det B = true →
        mat2F2Tr A = false → mat2F2Tr B = false → mat2F2Tr (mat2F2Mul A B) = false →
        mat2F2Mul A B = mat2F2Mul B A := by decide +kernel
    exact comm _ _ (det g) (det k) (h g) (h k) ((hom g k) ▸ h (mul g k))
