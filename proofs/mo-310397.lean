import OMAStatements.S_mo_310397
import Mathlib

/-!
The antidiagonal intertwines a diagonal and its reversal.
Use the Galois action law for involutivity and factor each diagonal
entry of the Euler determinant over the powers of a primitive root.
-/

set_option maxHeartbeats 1200000 in
open OMA.S_mo_310397 in
theorem OMA.solution : type_of% @OMA.S_mo_310397.main := by
  classical
  have hdg (n : ℕ) (α : Fin n → ℂ) (ha : ∀ i, α i ≠ 0) :
      unitaryTheta n (diagGL α ha) =
        diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (ha i.rev)) := by
    change PhiGL n * invTransposeAut n (diagGL α ha) * (PhiGL n)⁻¹ = _
    apply (mul_inv_eq_iff_eq_mul).mpr
    apply Units.ext
    change Phi n * (Matrix.diagonal (fun i => (α i)⁻¹)).transpose =
      Matrix.diagonal (fun i => (α i.rev)⁻¹) * Phi n
    rw [Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Phi, Matrix.of_apply]
    split
    · have h : j = i.rev := by
        apply Fin.ext
        rw [Fin.val_rev]
        omega
      rw [h, mul_comm]
    · rw [zero_mul, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, rfl⟩
    intro x y h
    exact SemidirectProduct.ext (congrArg (fun z : LGroupResGL2 n => z.left.1) h)
      (congrArg (fun z : LGroupResGL2 n => z.right) h)
  · intro n α ha
    exact Prod.ext rfl (hdg n α ha)
  · intro n g
    constructor
    · rw [pow_two]
      apply SemidirectProduct.ext
      · rfl
      · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
        decide
    · have hs : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
      have hm := map_mul (unitaryLAction n) (Multiplicative.ofAdd (1 : ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2))
      rw [hs, map_one] at hm
      have hi : unitaryTheta n (unitaryTheta n g) = g :=
        congrArg (fun e : MulAut (Matrix.GeneralLinearGroup (Fin n) ℂ) => e g) hm.symm
      rw [map_mul, hi, inv_mul_cancel_left]
  · intro n α ha
    rw [hdg, Units.val_mul, Matrix.det_mul]
    change (Matrix.diagonal α).det * (Matrix.diagonal (fun i : Fin n => (α i.rev)⁻¹)).det = 1
    rw [Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_inv_distrib]
    have hr : (∏ i : Fin n, α i.rev) = ∏ i, α i := Equiv.prod_comp Fin.revPerm α
    rw [hr, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)]
  · intro n d hd
    refine ⟨?_, fun _ _ => rfl, ?_, ?_⟩
    · intro x y h
      exact Prod.ext (congrArg (fun z : LGroupResGL n d => z.left 0) h)
        (congrArg (fun z : LGroupResGL n d => z.right) h)
    · intro g
      rw [← map_pow]
      change baseChangeGL n d (g ^ d, Multiplicative.ofAdd (1 : ZMod d) ^ d) = _
      have hp : Multiplicative.ofAdd (1 : ZMod d) ^ d = 1 := by
        change Multiplicative.ofAdd (d • (1 : ZMod d)) = Multiplicative.ofAdd 0
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
      exact congrArg (fun t => baseChangeGL n d (g ^ d, t)) hp
    · intro X α
      have : NeZero d := ⟨hd.ne'⟩
      let ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
      have hz : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
      have det (t : ℂ) (v : Fin n → ℂ) :
          Matrix.det (1 - t • Matrix.diagonal v) = ∏ i, (1 - t * v i) := by
        change Matrix.det (Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) - t • Matrix.diagonal v) = _
        simp only [← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal,
          Pi.smul_apply, smul_eq_mul]
      rw [Matrix.diagonal_pow]
      simp only [det, Pi.pow_apply]
      conv_rhs => rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      have fac := hz.pow_sub_pow_eq_prod_sub_mul 1 (X * α i) hd
      rw [one_pow, mul_pow] at fac
      rw [fac]
      symm
      refine Finset.prod_nbij (fun k : Fin d => ζ ^ k.val) ?_ ?_ ?_ ?_
      · intro k _
        apply (Polynomial.mem_nthRootsFinset hd _).mpr
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro a _ b _ he
        exact Fin.ext (hz.pow_inj a.isLt b.isLt he)
      · intro x hx
        obtain ⟨k, hk, he⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hd 1).mp hx)
        exact ⟨⟨k, hk⟩, Finset.mem_univ _, he⟩
      · intro k _
        exact congrArg (fun t : ℂ => 1 - t) (mul_assoc (ζ ^ k.val) X (α i))
