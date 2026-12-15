import OMAStatements.S_mo_342809
import Mathlib

/-!
Average each of the two representations over the group. The swap separates
their images and splits the remaining idempotent into two eigenprojections.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342809.main := by
  intro k W _ _ _ h6 ρ
  let G := Equiv.Perm (Fin 3)
  let R := Module.End k W
  let A (φ : G →* R) : R := (6 : k)⁻¹ • ∑ g, φ g
  have left (φ : G →* R) (g : G) : φ g * A φ = A φ := by
    unfold A
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [← map_mul]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) φ)
  have right (φ : G →* R) (g : G) : A φ * φ g = A φ := by
    unfold A
    rw [smul_mul_assoc, Finset.sum_mul]
    simp only [← map_mul]
    exact congrArg ((6 : k)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight g) φ)
  have idem (φ : G →* R) : A φ * A φ = A φ := by
    calc
      _ = (6 : k)⁻¹ • ∑ _g : G, A φ := by
        rw [← show (∑ g : G, φ g * A φ) = ∑ _g : G, A φ from
          Finset.sum_congr rfl (fun g _ => left φ g), ← Finset.sum_mul, ← smul_mul_assoc]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
        have card : Fintype.card G = 6 := by rw [Fintype.card_perm, Fintype.card_fin]; rfl
        rw [card, Nat.cast_ofNat, inv_mul_cancel₀ h6, one_smul]
  let τ : G →* R :=
    { toFun := fun g => ((Equiv.Perm.sign g : ℤ) : k) • ρ g
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [map_mul, Units.val_mul, Int.cast_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm (((Equiv.Perm.sign g : ℤ) : k))] }
  let P := A ρ
  let Q := A τ
  let M := 1 - P - Q
  let s : G := Equiv.swap 0 1
  let U := ρ s
  have h2 : (2 : k) ≠ 0 := by
    intro h
    apply h6
    rw [show (6 : k) = 2 * 3 by norm_num, h, zero_mul]
  have cancel (x : R) (e : x = -x) : x = 0 := by
    have t : (2 : k) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
    exact (smul_eq_zero.mp t).resolve_left h2
  have ts : τ s = -U := by
    change ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : k) • U = _
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have lq : U * Q = -Q := by
    have e := left τ s
    rw [ts, neg_mul, neg_eq_iff_eq_neg] at e
    exact e
  have rq : Q * U = -Q := by
    have e := right τ s
    rw [ts, mul_neg, neg_eq_iff_eq_neg] at e
    exact e
  have lp : U * P = P := left ρ s
  have rp : P * U = P := right ρ s
  have pq : P * Q = 0 := by
    apply cancel
    calc
      _ = (P * U) * Q := by rw [rp]
      _ = _ := by rw [mul_assoc, lq, mul_neg]
  have qp : Q * P = 0 := by
    apply cancel
    calc
      _ = Q * (U * P) := by rw [lp]
      _ = _ := by rw [← mul_assoc, rq, neg_mul]
  have pp : P * P = P := idem ρ
  have qq : Q * Q = Q := idem τ
  have pm : P * M = 0 := by simp [M, mul_sub, pp, pq]
  have qm : Q * M = 0 := by simp [M, mul_sub, qp, qq]
  have mm : M * M = M := by
    calc
      _ = (1 - P - Q) * M := rfl
      _ = _ := by rw [sub_mul, sub_mul, pm, qm, one_mul, sub_zero, sub_zero]
  have comm (g : G) : M * ρ g = ρ g * M := by
    have cq : Q * ρ g = ρ g * Q := by
      have e := (right τ g).trans (left τ g).symm
      change Q * (((Equiv.Perm.sign g : ℤ) : k) • ρ g) =
        ((Equiv.Perm.sign g : ℤ) : k) • ρ g * Q at e
      simp only [mul_smul_comm, smul_mul_assoc] at e
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
      · simpa [h] using e
      · simp [h] at e
        exact neg_injective e
    have a : P * ρ g = P := right ρ g
    have b : ρ g * P = P := left ρ g
    simp only [M, sub_mul, mul_sub, one_mul, mul_one, a, b, cq]
  refine ⟨pp, qq, mm, pq, qp, pm, ?_, qm, ?_, ?_, comm, ?_⟩
  · show M * P = 0
    simp [M, sub_mul, pp, qp]
  · show M * Q = 0
    simp [M, sub_mul, pq, qq]
  · show P + Q + (1 - P - Q) = 1
    abel
  have uu : U * U = 1 := by
    unfold U s
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  let V := U * M
  have mv : M * V = V := by
    have c : M * U = U * M := comm s
    unfold V
    rw [← mul_assoc, c, mul_assoc, mm]
  have vm : V * M = V := by unfold V; rw [mul_assoc, mm]
  have vv : V * V = M := by
    calc
      _ = U * (M * V) := mul_assoc U M V
      _ = U * (U * M) := by rw [mv]
      _ = M := by rw [← mul_assoc, uu, one_mul]
  let B := (2 : k)⁻¹ • ((1 + U) * M)
  let C := (2 : k)⁻¹ • ((1 - U) * M)
  change B + C = M ∧ B * B = B ∧ C * C = C ∧ B * C = 0 ∧ C * B = 0
  have half (x : R) : (2 : k)⁻¹ • (x + x) = x := by
    rw [← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hb : B = (2 : k)⁻¹ • (M + V) := by unfold B; rw [add_mul, one_mul]
  have hc : C = (2 : k)⁻¹ • (M - V) := by unfold C; rw [sub_mul, one_mul]
  rw [hb, hc]
  constructor
  · rw [← smul_add, show M + V + (M - V) = M + M by abel, half]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [smul_mul_assoc, mul_smul_comm]
  · rw [add_mul, mul_add M M V, mul_add V M V, mm, mv, vm, vv, add_comm V M, half]
  · rw [sub_mul, mul_sub M M V, mul_sub V M V, mm, mv, vm, vv,
      show M - V - (V - M) = (M - V) + (M - V) by abel, half]
  · rw [add_mul, mul_sub M M V, mul_sub V M V, mm, mv, vm, vv,
      show M - V + (V - M) = 0 by abel, smul_zero, smul_zero]
  · rw [sub_mul, mul_add M M V, mul_add V M V, mm, mv, vm, vv,
      show M + V - (V + M) = 0 by abel, smul_zero, smul_zero]
