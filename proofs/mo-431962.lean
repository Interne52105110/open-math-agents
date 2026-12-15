import OMAStatements.S_mo_431962
import Mathlib

/-!
Apply the automorphism to remove inverse terms. Two integer Frobenius steps
multiply both entries by p, so the odd iterate exhibits the sharp bound.
-/

open OMA.S_mo_431962 in
theorem OMA.solution : type_of% @OMA.S_mo_431962.main := by
  have powers : ∀ (p : Int) (m : Nat) (v : Int × Int),
      intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
      intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
    intro p m v
    have even : intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) := by
      induction m with
      | zero => simp [intFrobPow]
      | succ m ih =>
        rw [Nat.mul_succ, intFrobPow, intFrobPow, ih]
        simp only [Prod.mk.injEq, pow_succ]
        constructor <;> ring
    refine ⟨even, ?_⟩
    rw [intFrobPow, even]
    simp only [Prod.mk.injEq, and_true, pow_succ]
    ring
  have bound : ∀ (p : Int) (n : Nat), 2 ≤ p → 1 ≤ n →
      (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
      ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0)) := by
    intro p n hp hn
    constructor
    · intro v
      rw [(powers p n v).1]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · obtain _ | m := n
      · omega
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, (powers p m _).2]
      intro h
      have hd : p ^ (m + 1) ∣ p ^ m := by simpa only [mul_one] using h.2
      have hpos : 0 < p ^ m := by positivity
      have hle := Int.le_of_dvd hpos hd
      rw [pow_succ] at hle
      nlinarith
  refine ⟨?_, ?_, ?_, powers, bound, ?_⟩
  · intro R _ W v a b
    have hi : Function.Injective W.σ := fun x y h => (W.σ_left x).symm.trans ((congrArg W.σInv h).trans (W.σ_left y))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [frob11, versch11, W.σ_right, W.σ_mul, W.σ_p]
    · simp only [versch11, frob11, Prod.mk.injEq, W.σ_left, true_and]
      apply hi
      rw [W.σ_right, W.σ_mul, W.σ_p]
    · simp only [sympPairing, frob11, versch11, sub_eq_add_neg, W.σ_add, W.σ_neg,
        W.σ_mul, W.σ_p, W.σ_right]
      ring
    · simp only [sympPairing, frob11, sub_eq_add_neg, W.σ_add, W.σ_neg, W.σ_mul]
      ring
  · intro R _ W a c ha hc v
    have hi : Function.Injective W.σ := fun x y h => (W.σ_left x).symm.trans ((congrArg W.σInv h).trans (W.σ_left y))
    constructor
    · simp only [quatEnd, frob11, Prod.mk.injEq, W.σ_add, W.σ_mul, W.σ_p, ha, hc]
      constructor <;> ring
    · apply Prod.ext <;> apply hi <;>
        simp only [quatEnd, versch11, W.σ_add, W.σ_mul, W.σ_p, W.σ_right, ha, hc] <;> ring
  · intro M F V P e h k he
    exact ⟨rfl, (congrArg F he).trans (h e), he.symm, k e⟩
  · intro p hp
    have h := bound p 2 hp (by decide)
    refine ⟨?_, h.1, h.2, ?_⟩
    · intro v
      simp [zeroModPair, intFrobPow]
    · intro hh
      have hd : p ^ 2 ∣ p := hh.1
      have hle := Int.le_of_dvd (show 0 < p by omega) hd
      nlinarith
