import OMAStatements.S_mo_232631
import Mathlib

/-!
The skew condition at `ν`, with the inner sum taken over `A.support` (same support as `inner`
since `scale` never vanishes), gives `skew ν * psNorm α ν` as an explicit sum; each term is
computed using `degree (ρ + ν) = m + k`, `card (ρ + ν) = card ρ + card ν` and `card ≤ degree`,
and the identity is then checked term by term.
-/

open OMA.S_mo_232631 in
theorem OMA.solution : type_of% @OMA.S_mo_232631.main := by
  intro α hα m k A B hA _ inner outer skew hin hout hsk ν hν
  have hz : ∀ ρ : Part, z ρ ≠ 0 := by
    intro ρ
    unfold z
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast i.ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero _)
  have hdeg : ∀ ρ σ : Part, degree (ρ + σ) = degree ρ + degree σ := by
    intro ρ σ
    simp only [degree, Multiset.map_add, Multiset.sum_add]
  have hle : ∀ ρ : Part, Multiset.card ρ ≤ degree ρ := by
    intro ρ
    induction ρ using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [degree, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
      have := a.pos
      omega
  have hscale : ∀ ρ : Part, scale ρ ≠ 0 := by
    intro ρ
    unfold scale
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (pow_ne_zero _ two_ne_zero)) (hz ρ)
  have hsupp : inner.support = A.support := by
    ext ρ
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hin]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (hscale ρ) h⟩
  have hc : ∀ ρ ∈ A.support, Multiset.card ρ ≤ m := by
    intro ρ hρ
    have h1 := hle ρ
    have h2 := hA ρ hρ
    omega
  have hterm : ∀ ρ ∈ A.support, inner ρ * (outer (ρ + ν) * psNorm α (ρ + ν)) =
      scale ρ * A ρ * (((m + k).factorial : ℚ) * 2 ^ (m - Multiset.card ρ) *
        2 ^ (k - Multiset.card ν) * α ^ (Multiset.card ρ + Multiset.card ν) * B (ρ + ν)) := by
    intro ρ hρ
    have hd : Multiset.card ν ≤ k := by
      have := hle ν
      omega
    have hcρ := hc ρ hρ
    have key : scale (ρ + ν) * psNorm α (ρ + ν) = ((m + k).factorial : ℚ) *
        2 ^ (m - Multiset.card ρ) * 2 ^ (k - Multiset.card ν) *
        α ^ (Multiset.card ρ + Multiset.card ν) := by
      unfold scale psNorm
      rw [hdeg, hA ρ hρ, hν, Multiset.card_add,
        show m + k - (Multiset.card ρ + Multiset.card ν) =
          (m - Multiset.card ρ) + (k - Multiset.card ν) by omega,
        pow_add, div_mul_eq_mul_div, div_eq_iff (hz _)]
      ring
    calc inner ρ * (outer (ρ + ν) * psNorm α (ρ + ν))
        = scale ρ * A ρ * ((scale (ρ + ν) * psNorm α (ρ + ν)) * B (ρ + ν)) := by
          rw [hin, hout]; ring
      _ = _ := by rw [key]
  have hS := hsk ν
  rw [hsupp, Finset.sum_congr rfl hterm] at hS
  have hpn : psNorm α ν ≠ 0 := mul_ne_zero (hz ν) (pow_ne_zero _ hα)
  rw [← eq_div_iff hpn] at hS
  rw [div_eq_iff (hscale ν), hS, div_eq_iff hpn, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hcρ := hc ρ hρ
  have hK : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2c : (2 : ℚ) ^ Multiset.card ρ ≠ 0 := pow_ne_zero _ two_ne_zero
  have hZ := hz ν
  generalize scale ρ * A ρ = w
  generalize B (ρ + ν) = b
  unfold scale psNorm
  rw [hν, show (2 : ℚ) ^ m = 2 ^ (m - Multiset.card ρ) * 2 ^ Multiset.card ρ by
    rw [← pow_add, Nat.sub_add_cancel hcρ], div_pow, pow_add α]
  linear_combination
    (-(w * ((m + k).factorial : ℚ) * 2 ^ (m - Multiset.card ρ) * 2 ^ (k - Multiset.card ν) *
      α ^ Multiset.card ρ * α ^ Multiset.card ν * b) *
      ((2 : ℚ) ^ Multiset.card ρ * ((2 : ℚ) ^ Multiset.card ρ)⁻¹) * (z ν * (z ν)⁻¹)) *
      mul_inv_cancel₀ hK +
    (-(w * ((m + k).factorial : ℚ) * 2 ^ (m - Multiset.card ρ) * 2 ^ (k - Multiset.card ν) *
      α ^ Multiset.card ρ * α ^ Multiset.card ν * b) * (z ν * (z ν)⁻¹)) *
      mul_inv_cancel₀ h2c +
    (-(w * ((m + k).factorial : ℚ) * 2 ^ (m - Multiset.card ρ) * 2 ^ (k - Multiset.card ν) *
      α ^ Multiset.card ρ * α ^ Multiset.card ν * b)) * mul_inv_cancel₀ hZ
