import OMAStatements.S_mo_240336
import Mathlib

/-!
A five-cycle is conjugate to its square. Rescale its lift so this holds
in the linear group. Its central fifth power is then equal to its square,
so it is one. Trace and determinant now rule out a nontrivial lift.
-/

open Matrix Matrix.ProjGenLinGroup in
open scoped MatrixGroups in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨f, hf⟩
  let p : Equiv.Perm (Fin 5) := c[0,1,2,3,4]
  let q : Equiv.Perm (Fin 5) := c[1,2,4,3]
  have hp : p ^ 5 = 1 := by decide +kernel
  have hn : p ≠ 1 := by decide
  have hq : q * p * q⁻¹ = p ^ 2 := by decide
  obtain ⟨X, hx⟩ := mk_surjective (n := Fin 2) (R := ℂ) (f p)
  obtain ⟨Y, hy⟩ := mk_surjective (n := Fin 2) (R := ℂ) (f q)
  have he : mk (X ^ 2) = mk (Y * X * Y⁻¹) := by
    rw [map_pow, map_mul, map_mul, map_inv, hx, hy]
    have eq := congrArg f hq.symm
    rw [map_pow, map_mul, map_mul, map_inv] at eq
    exact eq
  obtain ⟨Z, hz, hz'⟩ := mk_eq_mk_iff'.mp he
  let A := X * Z
  have ha : mk A = f p := by
    rw [show A = X * Z from rfl, map_mul, mk_eq_one.mpr hz, mul_one, hx]
  have hc : Y * A * Y⁻¹ = A ^ 2 := by
    unfold A
    rw [← mul_assoc, mul_assoc (Y * X), ← Subgroup.mem_center_iff.mp hz Y⁻¹,
      ← mul_assoc, ← hz', (show Commute X Z from Subgroup.mem_center_iff.mp hz X).mul_pow,
      pow_two Z, mul_assoc]
  have h5 : A ^ 5 = 1 := by
    have hz5 : A ^ 5 ∈ Subgroup.center _ := mk_eq_one.mp (by
      rw [map_pow, ha]
      exact (map_pow f p 5).symm.trans ((congrArg f hp).trans (map_one f)))
    have hh := congrArg (fun g => g ^ 5) hc
    change (Y * A * Y⁻¹) ^ 5 = (A ^ 2) ^ 5 at hh
    rw [conj_pow, Subgroup.mem_center_iff.mp hz5 Y, mul_assoc, mul_inv_cancel,
      mul_one, ← pow_mul, Nat.mul_comm, pow_mul, pow_two] at hh
    exact mul_left_cancel (show A ^ 5 * A ^ 5 = A ^ 5 * 1 by rw [← hh, mul_one])
  have hd : A.val.det = 1 := by
    have h := congrArg GeneralLinearGroup.det hc
    rw [map_mul, map_mul, map_inv, map_pow, mul_comm _ (GeneralLinearGroup.det A),
      mul_assoc, mul_inv_cancel, mul_one, pow_two] at h
    have e : GeneralLinearGroup.det A = 1 := mul_left_cancel
      (show GeneralLinearGroup.det A * GeneralLinearGroup.det A =
        GeneralLinearGroup.det A * 1 by rw [← h, mul_one])
    exact congrArg Units.val e
  have ht : A.val.trace = (A.val ^ 2).trace := by
    rw [← trace_units_conj Y A.val]
    exact congrArg Matrix.trace (congrArg Units.val hc)
  have hpoly : (A.val.trace - 2) * (A.val.trace + 1) = 0 := by
    simp only [trace_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two] at ht
    rw [det_fin_two] at hd
    rw [trace_fin_two]
    linear_combination -ht + 2 * hd
  have hv : A.val ^ 5 = 1 := congrArg Units.val h5
  apply hn
  apply hf
  rw [map_one, ← ha]
  suffices A.val = 1 by rw [show A = 1 from Units.ext this, mk_one]; rfl
  rcases mul_eq_zero.mp hpoly with h | h
  · have hs : A.val ^ 2 = A.val + A.val - 1 := by
      rw [trace_fin_two] at h
      rw [det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination A.val 0 0 * h - hd
      · linear_combination A.val 0 1 * h
      · linear_combination A.val 1 0 * h
      · linear_combination A.val 1 1 * h - hd
    have hlin : ∀ n : ℕ, A.val ^ n = n • (A.val - 1) + 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, add_mul, smul_mul_assoc, sub_mul, ← pow_two, hs,
          one_mul, succ_nsmul]
        rw [show A.val + A.val - 1 - A.val = A.val - 1 by abel]
        abel
    rw [hlin, add_eq_right] at hv
    apply sub_eq_zero.mp
    ext i j
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hv
    change (5 : ℕ) • ((A.val - 1) i j) = 0 at e
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · have hs : A.val ^ 2 = -A.val - 1 := by
      rw [trace_fin_two] at h
      rw [det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination A.val 0 0 * h - hd
      · linear_combination A.val 0 1 * h
      · linear_combination A.val 1 0 * h
      · linear_combination A.val 1 1 * h - hd
    have h3 : A.val ^ 3 = 1 := by
      rw [pow_succ, hs, sub_mul, neg_mul, ← pow_two, hs, one_mul]
      abel
    rw [show 5 = 3 + 2 from rfl, pow_add, h3, one_mul] at hv
    rwa [pow_succ, hv, one_mul] at h3
