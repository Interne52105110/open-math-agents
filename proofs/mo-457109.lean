import OMAStatements.S_mo_457109
import Mathlib

/-!
Arithmetic derivatives: `d 0 = 0`, `d 1 = 0` from the Leibniz rule at `(0,0)`, `(1,1)`;
the extension of `f` is `d n = ∑_{p^e ∥ n} e f(p) (n / p)` and uniqueness follows by
strong induction writing `n = minFac n * (n / minFac n)`; additive derivations vanish.
Ring parts are direct manipulations; on `M_2(ℤ)` the inner derivation `[E₁₁, -]` with
`X = E₁₂`, `Y = E₂₁` is neither left nor right. Near-ring parts use group cancellation.
-/

open OMA.S_mo_457109 in
theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  have hP1 : ∀ d : ℕ → ℕ, IsArithDeriv d → d 0 = 0 ∧ d 1 = 0 := by
    intro d h
    have h0 := h 0 0
    have h1 := h 1 1
    simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul] at h0 h1
    exact ⟨h0, by omega⟩
  refine ⟨hP1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    let d : ℕ → ℕ := fun n => n.factorization.sum (fun p e => e * f p * (n / p))
    have hd0 : d 0 = 0 := by simp [d]
    have hLeib : IsArithDeriv d := by
      intro a b
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp only [zero_mul, hd0, add_zero]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp only [mul_zero, hd0, add_zero]
      show (a * b).factorization.sum (fun p e => e * f p * (a * b / p)) =
        a * b.factorization.sum (fun p e => e * f p * (b / p)) +
          a.factorization.sum (fun p e => e * f p * (a / p)) * b
      rw [Nat.factorization_mul ha.ne' hb.ne',
        Finsupp.sum_add_index' (fun p => by simp) (fun p e1 e2 => by ring), add_comm]
      congr 1
      · rw [Finsupp.mul_sum]
        apply Finsupp.sum_congr
        intro p hp
        have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors ((Nat.support_factorization b) ▸ hp)
        rw [Nat.mul_div_assoc a hpb]
        ring
      · rw [Finsupp.sum_mul]
        apply Finsupp.sum_congr
        intro p hp
        have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors ((Nat.support_factorization a) ▸ hp)
        rw [← Nat.div_mul_right_comm hpa b]
        ring
    have hprime : ∀ p : ℕ, p.Prime → d p = f p := by
      intro p hp
      show p.factorization.sum (fun q e => e * f q * (p / q)) = f p
      rw [hp.factorization, Finsupp.sum_single_index (by simp), Nat.div_self hp.pos,
        one_mul, mul_one]
    have huniq : ∀ d1 d2 : ℕ → ℕ, IsArithDeriv d1 → IsArithDeriv d2 →
        (∀ p : ℕ, p.Prime → d1 p = d2 p) → ∀ n, d1 n = d2 n := by
      intro d1 d2 h1 h2 hp n
      have h1' : ∀ a b, d1 (a * b) = a * d1 b + d1 a * b := h1
      have h2' : ∀ a b, d2 (a * b) = a * d2 b + d2 a * b := h2
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.lt_or_ge n 2 with hn | hn
        · interval_cases n
          · rw [(hP1 d1 h1).1, (hP1 d2 h2).1]
          · rw [(hP1 d1 h1).2, (hP1 d2 h2).2]
        · have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hn' : n = n.minFac * (n / n.minFac) :=
            (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
          rw [hn', h1', h2', ih (n / n.minFac) (Nat.div_lt_self (by omega) hmp.one_lt),
            hp _ hmp]
    refine ⟨d, ⟨hLeib, hprime⟩, fun d' hd' => funext fun n => ?_⟩
    exact huniq d' d hd'.1 hLeib (fun p hp => by rw [hd'.2 p hp, hprime p hp]) n
  · intro d h hadd n
    induction n with
    | zero => exact (hP1 d h).1
    | succ k ih => rw [hadd, ih, (hP1 d h).2]
  · intro R _ D
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := h 1 1
      have h0 := h 0 0
      simp only [mul_one, one_mul] at h1
      simp only [mul_zero, zero_mul, add_zero] at h0
      exact ⟨(add_left_cancel ((add_zero _).trans h1)).symm, h0⟩
    · have h1 := h 1 1
      have h0 := h 0 0
      simp only [mul_one, one_mul] at h1
      simp only [mul_zero, zero_mul, add_zero] at h0
      exact ⟨(add_left_cancel ((add_zero _).trans h1)).symm, h0⟩
    · have h1 := h 1 1
      have h0 := h 0 0
      simp only [mul_one] at h1
      simp only [mul_zero, add_zero] at h0
      exact ⟨(add_left_cancel ((add_zero _).trans h1)).symm, h0⟩
  · intro R _ D
    refine ⟨⟨fun h a b => ?_, fun h a b => ?_⟩, ⟨fun h a b => ?_, fun h a b => ?_⟩⟩
    · rw [h a b]; ring
    · rw [h a b]; ring
    · rw [h a b]; ring
    · rw [h a b]; ring
  · let E : Mat2Z := ⟨1, 0, 0, 0⟩
    refine ⟨fun X => E * X - X * E, fun a b => ?_, fun x y => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [mul_sub, sub_mul, mul_assoc]
      abel
    · simp only [mul_add, add_mul]
      abel
    · have h' := congrArg Mat2Z.a11 (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
      revert h'
      decide
    · have h' := congrArg Mat2Z.a11 (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
      revert h'
      decide
  · intro N D hD
    have hone : D N.one = N.zero := by
      have h := hD N.one N.one
      simp only [N.mul_one, N.one_mul] at h
      symm
      calc N.zero = N.add (N.neg (D N.one)) (D N.one) := (N.neg_add_cancel _).symm
        _ = N.add (N.neg (D N.one)) (N.add (D N.one) (D N.one)) := by rw [← h]
        _ = N.add (N.add (N.neg (D N.one)) (D N.one)) (D N.one) := (N.add_assoc _ _ _).symm
        _ = D N.one := by rw [N.neg_add_cancel, N.zero_add]
    have hzero : D N.zero = N.zero := by
      have h := hD N.zero N.zero
      simp only [N.mul_zero, N.zero_mul, N.add_zero] at h
      exact h
    refine ⟨hone, hzero, fun hadd n => ?_⟩
    induction n with
    | zero => exact hzero
    | succ k ih =>
      show D (N.add (nearNatCast N k) N.one) = N.zero
      rw [hadd, ih, hone, N.add_zero]
