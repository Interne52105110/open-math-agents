import OMAStatements.S_mo_216289
import Mathlib

/-!
Multiply square roots and use divisibility to transfer the lower term.
Testing the constant sequence at p recovers the coefficient.
-/

open OMA.S_mo_216289  in
theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  have sq (n : ℕ) : root n * root n = (n : ℂ) := by
    unfold root
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  have mul (p n : ℕ) : root (p*n) = root p * root n := by
    simp [root, Real.sqrt_mul (Nat.cast_nonneg p)]
  have step (p : ℕ) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
      hecke p (p * u) (half a) n = root p * half (hecke p u a) n := by
    simp only [hecke, half]
    rw [mul]
    split
    · next h =>
        have e : root p * root (n/p) = root n := by rw [← mul, Nat.mul_div_cancel' h]
        rw [← e, ← sq p]
        ring
    · ring
  refine ⟨fun a n => by unfold half; rw [← mul_assoc, sq], ?_, ?_⟩
  · intro p hp u v
    refine ⟨fun h => ?_, fun e => e.symm ▸ step p u⟩
    have e := (h (fun _ => 1) p).trans (step p u (fun _ => 1) p).symm
    simpa [hecke, half, Nat.div_self hp, root] using e
  · intro p k χ lam a h n
    rw [show χ * (p : ℂ)^(k+1) = p * (χ * (p : ℂ)^k) by ring, step]
    unfold half
    rw [h]
    ring
