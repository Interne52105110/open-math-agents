import OMAStatements.S_mo_221885
import Mathlib

/-!
The progression contributes exactly one on its parity class within the endpoints.
Count the even indices and the single central term separately for the total.
-/

open OMA.S_mo_221885 in
theorem OMA.solution : type_of% @OMA.S_mo_221885.main := by
  have count : ∀ (n : ℕ) (a d : ℤ),
      natSumInt n (fun k => if (2 * k : ℤ) - a = d then 1 else 0) =
      if 0 ≤ d + a ∧ d + a < 2 * n ∧ (d + a) % 2 = 0 then 1 else 0 := by
    intro n a d
    induction n with
    | zero => rw [natSumInt]; split <;> omega
    | succ n ih =>
      rw [natSumInt, ih]
      split_ifs <;> omega
  have coeff (M : ℕ) (d : ℤ) :
      kauffmanSOCoeff M d = (if d = 0 then 1 else 0) +
        if 0 ≤ d + ↑(M - 2 : ℕ) ∧ d + ↑(M - 2 : ℕ) < 2 * (↑(M - 1 : ℕ) : ℤ) ∧
          (d + ↑(M - 2 : ℕ)) % 2 = 0 then 1 else 0 := by
    unfold kauffmanSOCoeff
    rw [count]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    cases j <;> simp [mulOneMinusQ, homflyUnknotCoeff]
    split_ifs <;> omega
  · intro N j
    by_cases h : j < N
    · simp [homflyEulerSpec, homflyUnknotCoeff, h, Nat.not_le.mpr h]
    · simp [homflyEulerSpec, homflyUnknotCoeff, h, Nat.le_of_not_lt h]
  · intro i j k
    rcases j with _ | _ | j <;>
      simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
    split_ifs <;> omega
  · intro M h d
    rw [mulQMinusQInv, coeff, coeff]
    split_ifs <;> omega
  · intro M h d
    rw [coeff, coeff]
    split_ifs <;> omega
  · intro M h
    have partialSum (n : ℕ) (hn : n ≤ 2 * M - 3) :
        natSumInt n (fun j => kauffmanSOCoeff M ((j : ℤ) - ↑(M - 2 : ℕ))) =
        (↑((n + 1) / 2 : ℕ) : ℤ) + if M - 2 < n then 1 else 0 := by
      induction n with
      | zero => simp [natSumInt]
      | succ n ih =>
        rw [natSumInt, ih (by omega), coeff]
        split_ifs <;> omega
    rw [kauffmanSOTotalDim, partialSum _ le_rfl]
    split <;> omega
  · intro N h
    constructor
    · rw [coeff]
      split_ifs <;> omega
    · intro d hd
      rw [coeff]
      split_ifs <;> omega
  · intro N h
    constructor
    · rw [coeff]
      split_ifs <;> omega
    · intro d hd he
      rw [coeff]
      split_ifs <;> omega
