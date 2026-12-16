import OMAStatements.S_mo_474803
import Mathlib

/-!
Apply the eigenvalue equation at powers of p and induct on the determinant identity.
The recursive logarithm counts the exponent because its fuel dominates that exponent.
-/

open OMA.S_mo_474803 in
theorem OMA.solution : type_of% @OMA.S_mo_474803.main := by
  have base :
    (∀ (p k : Nat) (chi_p : Int) (f : Nat → Int),
      2 ≤ p →
      f 1 = 1 →
      (∀ n : Nat, heckeOp p k chi_p f n = f p * f n) →
      (f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int)) ∧
      (∀ m : Nat,
        f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m)) ∧
      (∀ m : Nat,
        f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2)) =
          (chi_p * ((p ^ (k - 1) : Nat) : Int)) ^ (m + 1)) ∧
      (chi_p = 0 → f p * f p - f (p * p) = 0 ∧ ∀ m : Nat, f (p ^ m) = (f p) ^ m)) := by
    intro p k χ f hp h1 h
    have pos : 0 < p := by omega
    have r (m : ℕ) :
        f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - χ * (↑(p ^ (k - 1) : ℕ) : ℤ) * f (p ^ m) := by
      have e := h (p ^ (m+1))
      unfold heckeOp at e
      rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero m)), ← pow_succ',
        pow_succ p m, Nat.mul_div_cancel _ pos] at e
      rw [pow_succ p m]
      exact eq_sub_of_add_eq e
    have d := r 0
    simp only [Nat.zero_add, pow_zero, pow_one, pow_two, h1, mul_one] at d
    refine ⟨by omega, r, ?_, ?_⟩
    · intro m
      induction m with
      | zero => simp only [Nat.zero_add, pow_zero, pow_one, pow_two, h1, one_mul]; omega
      | succ m ih =>
        rw [r (m+1), pow_succ (χ * (↑(p ^ (k - 1) : ℕ) : ℤ)) (m+1), ← ih]
        linear_combination f (p ^ (m+2)) * r m
    · intro hχ
      subst χ
      simp only [zero_mul, sub_zero] at d
      refine ⟨by omega, fun m => ?_⟩
      induction m with
      | zero => simp [h1]
      | succ m ih =>
        have e := h (p^m)
        simp only [heckeOp, zero_mul, add_zero, ← pow_succ'] at e
        rw [e, ih, pow_succ']
  have wt : (∀ (p k : Nat) (chi_p : Int) (f : Nat → Int),
        2 ≤ p → 1 ≤ k → (chi_p = 1 ∨ chi_p = -1) →
        f 1 = 1 →
        (∀ n : Nat, heckeOp p k chi_p f n = f p * f n) →
        f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k) := by
    intro p k χ f hp hk hc h1 h
    have pos : 0 < p := by omega
    have aux (m fuel : ℕ) (hf : m ≤ fuel) : padicLogAux p fuel (p^m) = m := by
      induction m generalizing fuel with
      | zero =>
        cases fuel with
        | zero => rfl
        | succ n => simp [padicLogAux, Nat.mod_eq_of_lt (show 1 < p by omega)]
      | succ m ih =>
        cases fuel with
        | zero => omega
        | succ n =>
          rw [padicLogAux, if_pos ⟨hp, pow_pos pos _, Nat.mod_eq_zero_of_dvd
            (dvd_pow_self p (Nat.succ_ne_zero m))⟩, pow_succ, Nat.mul_div_cancel _ pos,
            ih n (by omega), Nat.add_comm]
    have bound (m : ℕ) : m ≤ p ^ m := by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [pow_succ]
        have := pow_pos pos m
        nlinarith
    unfold recoverWeight padicLog
    rw [(base p k χ f hp h1 h).1]
    rcases hc with rfl | rfl <;> simp only [neg_mul, one_mul, Int.natAbs_neg,
      Int.natAbs_natCast, show padicLogAux p (p^(k-1)) (p^(k-1)) = k-1 from aux _ _ (bound _)] <;> constructor
    · positivity
    · omega
    · exact neg_ne_zero.mpr (by positivity)
    · omega
  refine ⟨base, ⟨wt, ?_⟩, ?_⟩
  · intro p k l χ ψ f g hp hk hl hc hd hf hg h i e d
    have a := (wt p k χ f hp hk hc hf h).2
    rw [e, d, (wt p l ψ g hp hl hd hg i).2] at a
    subst l
    have b := (base p k χ f hp hf h).1
    rw [e, d, (base p k ψ g hp hg i).1] at b
    have pos : 0 < p := by omega
    exact ⟨rfl, mul_right_cancel₀ (by positivity) b.symm⟩
  · set_option synthInstance.maxSize 4096 in
      decide +kernel
