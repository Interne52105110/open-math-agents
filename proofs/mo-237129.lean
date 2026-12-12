import OMAStatements.S_mo_237129
import Mathlib

/-!
Since `p` is idempotent, `(z • p) ^ (n + 1) = z ^ (n + 1) • p`, so the exponential series of `z • p`
sums to `exp z • p + (1 - p) = 1 + (exp z - 1) • p`. Then `(1 + a • p) * (1 + b • p) =
1 + (a + b + a * b) • p` gives the group law, the values at `0` and `1`, and unitarity from
`conj (exp (2πit)) * exp (2πit) = 1` (with `star p = p`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hpp hsp γ
  have hmul : ∀ a b : ℂ, (1 + a • p) * (1 + b • p) = 1 + (a + b + a * b) • p := by
    intro a b
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, hpp, add_smul, add_smul]
    abel
  have hcl : ∀ z : ℂ, NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
    intro z
    have hpow : ∀ n : ℕ, (z • p) ^ (n + 1) = z ^ (n + 1) • p := by
      intro n
      induction n with
      | zero => rw [zero_add, pow_one, pow_one]
      | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, hpp, ← pow_succ]
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • p)
    have h3 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const p).add
      (hasSum_ite_eq (0 : ℕ) (1 - p))
    have hf : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • p) ^ n) =
        fun n : ℕ => (((n.factorial : ℂ)⁻¹) • z ^ n) • p + (if n = 0 then 1 - p else 0) := by
      funext n
      cases n with
      | zero => simp
      | succ n => rw [hpow, smul_smul, smul_eq_mul, if_neg (Nat.succ_ne_zero n), add_zero]
    rw [hf] at h1
    rw [h1.unique h3, ← Complex.exp_eq_exp_ℂ, sub_smul, one_smul]
    abel
  have hγ : ∀ t : ℝ, γ t = 1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p :=
    fun t => hcl _
  have hEE : ∀ t : ℝ, star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = 1 := by
    intro t
    have hc : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
      rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat]
      ring
    rw [show star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) =
        (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) from rfl,
      ← Complex.exp_conj, hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨hγ, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [hγ, hγ, hγ, hmul, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 2
    ring
  · rw [hγ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_smul, add_zero]
  · rw [hγ, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, sub_self, zero_smul, add_zero]
  · intro t
    have hs : star (γ t) = 1 + (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) - 1) • p := by
      rw [hγ, star_add, star_one, star_smul, hsp, star_sub, star_one]
    have h0 : (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) - 1) +
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
        (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) - 1) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) = 0 := by
      linear_combination hEE t
    have h0' : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
        (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) - 1) +
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) *
        (star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) - 1) = 0 := by
      linear_combination hEE t
    constructor
    · rw [hs, hγ, hmul, h0, zero_smul, add_zero]
    · rw [hs, hγ, hmul, h0', zero_smul, add_zero]
