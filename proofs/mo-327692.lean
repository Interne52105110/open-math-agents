import OMAStatements.S_mo_327692
import Mathlib

/-!
Count walks starting at each group element by their first step.
Eliminating the reflections gives eigenvalues four and one for the
two-step walk on the sum and the centered return series respectively.
-/

open PowerSeries in
open OMA.S_mo_327692 in
theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  let F (g : DihedralGroup 3) := PowerSeries.mk fun n =>
    ∑ w : Fin n → Fin 2, if g * (List.ofFn fun i => gen (w i)).prod = 1 then (1 : ℚ) else 0
  have step (g : DihedralGroup 3) :
      F g = C (if g = 1 then (1 : ℚ) else 0) + X * (F (g * gen 0) + F (g * gen 1)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => by_cases h : g = 1 <;> simp [F, coeff_zero_eq_constantCoeff, h]
    | succ n =>
      simp only [F, coeff_mk, map_add, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero,
        if_false, zero_add]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
        Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Fin.consEquiv, List.ofFn_succ, ← mul_assoc]
  let a := F (DihedralGroup.r 0 : DihedralGroup 3)
  let b := F (DihedralGroup.r 1 : DihedralGroup 3)
  let c := F (DihedralGroup.r 2 : DihedralGroup 3)
  let u := F (DihedralGroup.sr 0 : DihedralGroup 3)
  let v := F (DihedralGroup.sr 1 : DihedralGroup 3)
  let w := F (DihedralGroup.sr 2 : DihedralGroup 3)
  have ha : a = 1 + X * (u + v) := by
    have h := step (DihedralGroup.r 0 : DihedralGroup 3)
    rw [show (DihedralGroup.r 0 : DihedralGroup 3) * gen 0 = (DihedralGroup.sr 0 : DihedralGroup 3) by decide,
      show (DihedralGroup.r 0 : DihedralGroup 3) * gen 1 = (DihedralGroup.sr 1 : DihedralGroup 3) by decide,
      if_pos (by decide), map_one] at h
    exact h
  have hb : b = X * (w + u) := by
    have h := step (DihedralGroup.r 1 : DihedralGroup 3)
    rw [show (DihedralGroup.r 1 : DihedralGroup 3) * gen 0 = (DihedralGroup.sr 2 : DihedralGroup 3) by decide,
      show (DihedralGroup.r 1 : DihedralGroup 3) * gen 1 = (DihedralGroup.sr 0 : DihedralGroup 3) by decide,
      if_neg (by decide), map_zero, zero_add] at h
    exact h
  have hc : c = X * (v + w) := by
    have h := step (DihedralGroup.r 2 : DihedralGroup 3)
    rw [show (DihedralGroup.r 2 : DihedralGroup 3) * gen 0 = (DihedralGroup.sr 1 : DihedralGroup 3) by decide,
      show (DihedralGroup.r 2 : DihedralGroup 3) * gen 1 = (DihedralGroup.sr 2 : DihedralGroup 3) by decide,
      if_neg (by decide), map_zero, zero_add] at h
    exact h
  have hu : u = X * (a + b) := by
    have h := step (DihedralGroup.sr 0 : DihedralGroup 3)
    rw [show (DihedralGroup.sr 0 : DihedralGroup 3) * gen 0 = (DihedralGroup.r 0 : DihedralGroup 3) by decide,
      show (DihedralGroup.sr 0 : DihedralGroup 3) * gen 1 = (DihedralGroup.r 1 : DihedralGroup 3) by decide,
      if_neg (by decide), map_zero, zero_add] at h
    exact h
  have hv : v = X * (c + a) := by
    have h := step (DihedralGroup.sr 1 : DihedralGroup 3)
    rw [show (DihedralGroup.sr 1 : DihedralGroup 3) * gen 0 = (DihedralGroup.r 2 : DihedralGroup 3) by decide,
      show (DihedralGroup.sr 1 : DihedralGroup 3) * gen 1 = (DihedralGroup.r 0 : DihedralGroup 3) by decide,
      if_neg (by decide), map_zero, zero_add] at h
    exact h
  have hw : w = X * (b + c) := by
    have h := step (DihedralGroup.sr 2 : DihedralGroup 3)
    rw [show (DihedralGroup.sr 2 : DihedralGroup 3) * gen 0 = (DihedralGroup.r 1 : DihedralGroup 3) by decide,
      show (DihedralGroup.sr 2 : DihedralGroup 3) * gen 1 = (DihedralGroup.r 2 : DihedralGroup 3) by decide,
      if_neg (by decide), map_zero, zero_add] at h
    exact h
  have total : (1 - 4 * X ^ 2) * (a + b + c) = 1 := by
    linear_combination ha + hb + hc + 2 * X * hu + 2 * X * hv + 2 * X * hw
  have center : (1 - X ^ 2) * (2 * a - b - c) = 2 := by
    linear_combination 2 * ha - hb - hc + X * hu + X * hv - 2 * X * hw
  have t : a + b + c = (1 - 4 * X ^ 2)⁻¹ := by
    calc
      _ = ((1 - 4 * X ^ 2)⁻¹ * (1 - 4 * X ^ 2)) * (a + b + c) := by
        rw [PowerSeries.inv_mul_cancel _ (by simp), one_mul]
      _ = _ := by rw [mul_assoc, total, mul_one]
  have s : 2 * a - b - c = 2 * (1 - X ^ 2)⁻¹ := by
    calc
      _ = ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)) * (2 * a - b - c) := by
        rw [PowerSeries.inv_mul_cancel _ (by simp), one_mul]
      _ = _ := by rw [mul_assoc, center, mul_comm]
  have third : C (1 / 3 : ℚ) * (3 : PowerSeries ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 3, ← map_mul]
    norm_num
  trans a
  · apply PowerSeries.ext
    intro n
    simp [a, F, Finset.sum_boole]
  · rw [← s, ← t]
    linear_combination -a * third
