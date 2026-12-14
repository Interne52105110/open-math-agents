import OMAStatements.S_mo_99632
import Mathlib

/-!
Rewrite the recursive sums as finite sums and exchange the fiber sums.
The difference of points one and zero distinguishes the two maps on the cycle.
-/

open OMA.S_mo_99632 in
theorem OMA.solution : type_of% @OMA.S_mo_99632.main := by
  have fs {n : ℕ} (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ⟨(1, 0), by decide⟩⟩
  · intro n m M
    have deg (D : Fin n → ℤ) : divDeg (pushDiv M.toFun D) = divDeg D := by
      simp only [divDeg, pushDiv, fs]
      rw [Finset.sum_comm]
      simp
    have pp (D : Fin m → ℤ) (Q : Fin m) :
        pushDiv M.toFun (pullDiv M.toFun M.ram D) Q = (M.deg : ℤ) * D Q := by
      rw [← M.fiber_deg Q]
      simp only [pushDiv, pullDiv, fs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : M.toFun i = Q <;> simp [e]
    refine ⟨deg, ?_, ?_, pp, ?_, ?_⟩
    · intro P R Q
      have aux (T : Fin n) : (∑ i, if M.toFun i = Q then deltaDiv T i else 0) =
          deltaDiv (M.toFun T) Q := by
        rw [Finset.sum_eq_single T]
        · simp [deltaDiv, eq_comm]
        · intro i _ hi
          simp [deltaDiv, hi]
        · simp
      simp only [pushDiv, fs] 
      rw [← aux P, ← aux R, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : M.toFun i = Q <;> simp [e]
    · intro D
      rw [← deg (pullDiv M.toFun M.ram D)]
      simp only [divDeg, fs, pp, Finset.mul_sum]
    · intro D f
      simp only [divPair, pushDiv, fs, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    · intro D g
      simp only [divPair, pullDiv, traceFun, fs, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp [mul_left_comm, mul_assoc]
  · intro n σ τ h k D i
    have eq (j : Fin n) : τ j = i ↔ j = σ i :=
      ⟨fun e => (k j).symm.trans (congrArg σ e), fun e => by rw [e, h]⟩
    simp [pullDiv, pushDiv, fs, eq]
  · refine ⟨![-1, 1, 0, 0, 0], by decide, ?_⟩
    rintro ⟨_, q, h⟩
    change 3 - 2 = 5 * q at h
    omega
  · intro v
    unfold phiShear phiDual
    dsimp
    exact congrArg₂ Prod.mk (by ring) (by ring)
  · intro v
    unfold phiDual phiShear
    dsimp
    exact congrArg₂ Prod.mk (by ring) (by ring)
