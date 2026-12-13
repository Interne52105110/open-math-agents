import OMAStatements.S_mo_280712
import Mathlib

/-!
Differentiate each radial monomial and angular exponential twice.
The two contributions cancel since the squares of n and its absolute
value agree. Compare the three series termwise using the square of
the difference between the absolute frequency and one.
-/

open OMA.S_mo_280712 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_280712.main := by
  constructor
  · intro n a r θ
    dsimp only
    have hp (k : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) ^ k)
        ((k : ℂ) * (x : ℂ) ^ (k - 1)) x :=
      (hasDerivAt_pow k (x : ℂ)).comp_ofReal
    constructor
    · let E := fun x : ℝ => Complex.exp ((n : ℂ) * (x : ℂ) * I)
      let b := ((n : ℂ) * 1) * I
      have he (x : ℝ) : HasDerivAt E (E x * b) x := by
        have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
          (hasDerivAt_id (x : ℂ)).comp_ofReal
        exact ((hx.const_mul (n : ℂ)).mul_const I).cexp
      have angular (z : ℂ) :
          deriv (fun s => deriv (fun x => z * E x) s) θ = -(n : ℂ)^2 * z * E θ := by
        rw [show (fun s => deriv (fun x => z * E x) s) = (fun s => z * (E s * b))
              from funext fun s => ((he s).const_mul z).deriv,
            (((he θ).mul_const b).const_mul z).deriv]
        unfold b
        linear_combination z * E θ * (n : ℂ)^2 * Complex.I_sq
      have radial (k : ℕ) (z : ℂ) :
          (r : ℂ)^2 * deriv (fun s => deriv (fun x : ℝ => a * (x : ℂ)^k * z) s) r +
          (r : ℂ) * deriv (fun x : ℝ => a * (x : ℂ)^k * z) r =
            (k : ℂ)^2 * (a * (r : ℂ)^k) * z := by
        have d (s : ℝ) := (((hp k s).const_mul a).mul_const z).deriv
        rw [funext d,
          ((((hp (k-1) r).const_mul (k : ℂ)).const_mul a).mul_const z).deriv]
        match k with
        | 0 => simp
        | 1 =>
          simp
          ring
        | l + 2 =>
          rw [show l + 2 - 1 = l + 1 by omega, Nat.add_sub_cancel, pow_succ (r : ℂ) (l+1), pow_succ (r : ℂ) l]
          push_cast
          ring
      rw [radial n.natAbs (E θ), angular (a * (r : ℂ)^n.natAbs)]
      have hn : (n.natAbs : ℂ)^2 = (n : ℂ)^2 := by
        cases n <;> simp
        ring
      rw [hn]
      ring
    · rw [(hp n.natAbs 1).deriv]
      simp
  · intro c hc
    have hn (n : ℤ) : (n.natAbs : ℝ)^2 = (n : ℝ)^2 := by
      cases n <;> simp
      ring
    have h0 : Summable (fun n => ‖c n‖ ^ 2) := by
      apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hc
      intro n
      exact le_mul_of_one_le_left (sq_nonneg _) (by simp)
    constructor
    · constructor
      · intro h
        apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ h
        intro n
        rw [mul_pow, hn]
        exact mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)
      · intro h
        apply (h0.add h).congr
        intro n
        simp only [mul_pow, hn, add_mul, one_mul]
    · intro h
      have hb (n : ℤ) : (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2 ≤
          2 * ((1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2) := by
        rw [← mul_assoc, ← hn]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n.natAbs : ℝ) - 1)])
          (sq_nonneg _)
      have hs := Summable.of_nonneg_of_le (fun n => by positivity) hb (h.mul_left 2)
      exact ⟨hs, (hs.tsum_le_tsum hb (h.mul_left 2)).trans_eq (tsum_mul_left)⟩
