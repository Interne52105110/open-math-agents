import OMAStatements.S_mo_429138
import Mathlib

/-!
Encode products of generators by positive integers through prime factorizations: the function
`F n = (productValue r n) ^ (-s)` is completely multiplicative on ℕ and sends the `k`-th prime to
`r k ^ (-s)`. Its norm series is summable because the partial products of the real Euler product
are bounded by `exp (K * ∑ r k ^ (-Re s))`. Mathlib's Euler products for `F` and for `μ * F`,
reindexed by `Nat.nth Nat.Prime`, give both identities, and multiplying them gives `zeta * M = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429138.main := by
  intro r hr hrMono _ hUnique c hc hDecay s hs term muTerm zeta
  have hrpos : ∀ k, 0 < r k := fun k => lt_trans zero_lt_one (hr k)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = s.re := ⟨_, rfl⟩
  have hσc : c < σ := by rw [hσ]; exact hs
  have hxpos : ∀ k, 0 < r k ^ (-σ) := fun k => Real.rpow_pos_of_pos (hrpos k) _
  have hxle : ∀ k, r k ^ (-σ) ≤ r 0 ^ (-σ) := fun k =>
    Real.rpow_le_rpow_of_nonpos (hrpos 0) (hrMono.monotone (Nat.zero_le k)) (by linarith)
  have hx0 : r 0 ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (hr 0) (by linarith)
  have hxsum : Summable (fun k => r k ^ (-σ)) :=
    Summable.of_nonneg_of_le (fun k => (hxpos k).le)
      (fun k => Real.rpow_le_rpow_of_exponent_le (hr k).le (by linarith)) hDecay
  have hnorm : ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, ← hσ]
  -- facts on productValue
  have hpvpos : ∀ n, 0 < OMA.S_mo_429138.productValue r n := by
    intro n
    unfold OMA.S_mo_429138.productValue Finsupp.prod
    exact Finset.prod_pos fun p _ => pow_pos (hrpos _) _
  have hpv1 : OMA.S_mo_429138.productValue r 1 = 1 := by
    unfold OMA.S_mo_429138.productValue
    rw [Nat.factorization_one, Finsupp.prod_zero_index]
  have hpvmul : ∀ m n, m ≠ 0 → n ≠ 0 → OMA.S_mo_429138.productValue r (m * n) =
      OMA.S_mo_429138.productValue r m * OMA.S_mo_429138.productValue r n := by
    intro m n hm hn
    unfold OMA.S_mo_429138.productValue
    rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index']
    · intro a
      exact pow_zero _
    · intro a b₁ b₂
      exact pow_add _ _ _
  have hpvp : ∀ p, p.Prime →
      OMA.S_mo_429138.productValue r p = r (Nat.count Nat.Prime p) := by
    intro p hp
    unfold OMA.S_mo_429138.productValue
    rw [hp.factorization, Finsupp.prod_single_index, pow_one]
    exact pow_zero _
  -- the completely multiplicative function
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, ∀ n, F n =
      if n = 0 then 0 else ((OMA.S_mo_429138.productValue r n : ℝ) : ℂ) ^ (-s) :=
    ⟨_, fun _ => rfl⟩
  have hF0 : F 0 = 0 := by rw [hF, if_pos rfl]
  have hF1 : F 1 = 1 := by
    rw [hF, if_neg one_ne_zero, hpv1, Complex.ofReal_one, Complex.one_cpow]
  have hFmul : ∀ m n, F (m * n) = F m * F n := by
    intro m n
    rcases eq_or_ne m 0 with hm | hm
    · rw [hm, zero_mul, hF0, zero_mul]
    rcases eq_or_ne n 0 with hn | hn
    · rw [hn, mul_zero, hF0, mul_zero]
    rw [hF, hF, hF, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, hpvmul m n hm hn,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hpvpos m).le (hpvpos n).le]
  have hFp : ∀ p, p.Prime → F p = ((r (Nat.count Nat.Prime p) : ℝ) : ℂ) ^ (-s) := by
    intro p hp
    rw [hF, if_neg hp.ne_zero, hpvp p hp]
  let fHom : ℕ →*₀ ℂ :=
    { toFun := F, map_zero' := hF0, map_one' := hF1, map_mul' := hFmul }
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = ‖F n‖ := ⟨_, fun _ => rfl⟩
  have hG1 : G 1 = 1 := by rw [hG, hF1, norm_one]
  have hGmul : ∀ m n, G (m * n) = G m * G n := by
    intro m n
    rw [hG, hG, hG, hFmul, norm_mul]
  let gHom : ℕ →* ℝ := { toFun := G, map_one' := hG1, map_mul' := hGmul }
  have hgp : ∀ p, p.Prime → gHom p = r (Nat.count Nat.Prime p) ^ (-σ) := by
    intro p hp
    show G p = _
    rw [hG, hFp p hp, hnorm _ (hrpos _)]
  have hglt : ∀ {p : ℕ}, p.Prime → ‖gHom p‖ < 1 := by
    intro p hp
    rw [hgp p hp, Real.norm_of_nonneg (hxpos _).le]
    exact lt_of_le_of_lt (hxle _) hx0
  -- bound on the partial Euler products
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 - r 0 ^ (-σ))⁻¹ := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    exact inv_pos.mpr (by linarith)
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ r 0 ^ (-σ) → (1 - y)⁻¹ ≤ Real.exp (K * y) := by
    intro y hy0 hy1
    have h1y : 0 < 1 - y := by linarith
    have hK1 : 1 ≤ K * (1 - y) := by
      rw [hK, inv_mul_eq_div, one_le_div (by linarith)]
      linarith
    calc (1 - y)⁻¹ ≤ K * y + 1 := by
          rw [inv_le_iff_one_le_mul₀' h1y]
          nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hK1)]
      _ ≤ Real.exp (K * y) := Real.add_one_le_exp _
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' k, r k ^ (-σ) := ⟨_, rfl⟩
  have hsumP : ∀ N : ℕ, ∑ p ∈ N.primesBelow, gHom p ≤ S := by
    intro N
    have h1 : ∑ p ∈ N.primesBelow, gHom p =
        ∑ k ∈ N.primesBelow.image (Nat.count Nat.Prime), r k ^ (-σ) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun p hp => hgp p (Nat.prime_of_mem_primesBelow hp)
      · intro a ha b hb hab
        exact Nat.count_injective (Nat.prime_of_mem_primesBelow ha)
          (Nat.prime_of_mem_primesBelow hb) hab
    rw [h1, hS]
    exact hxsum.sum_le_tsum _ (fun k _ => (hxpos k).le)
  have hprod_le : ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - gHom p)⁻¹ ≤ Real.exp (K * S) := by
    intro N
    calc ∏ p ∈ N.primesBelow, (1 - gHom p)⁻¹
        ≤ ∏ p ∈ N.primesBelow, Real.exp (K * gHom p) := by
          apply Finset.prod_le_prod
          · intro p hp
            rw [hgp p (Nat.prime_of_mem_primesBelow hp)]
            exact inv_nonneg.mpr (by linarith [hxle (Nat.count Nat.Prime p)])
          · intro p hp
            rw [hgp p (Nat.prime_of_mem_primesBelow hp)]
            exact key _ (hxpos _).le (hxle _)
      _ = Real.exp (∑ p ∈ N.primesBelow, K * gHom p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (K * S) := by
          rw [Real.exp_le_exp, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsumP N) hKpos.le
  -- summability of the norms
  have hsumF : Summable (fun n => ‖F n‖) := by
    refine summable_of_sum_le (c := Real.exp (K * S)) (fun n => norm_nonneg _) (fun u => ?_)
    obtain ⟨-, hS2⟩ :=
      EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := gHom)
        hglt (u.sup id + 1)
    have hS3 : HasSum ((u.sup id + 1).smoothNumbers.indicator G)
        (∏ p ∈ (u.sup id + 1).primesBelow, (1 - gHom p)⁻¹) :=
      hasSum_subtype_iff_indicator.mp hS2
    calc ∑ x ∈ u, ‖F x‖ = ∑ x ∈ u, (u.sup id + 1).smoothNumbers.indicator G x := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rcases eq_or_ne x 0 with hx0 | hx0
          · rw [hx0, hF0, norm_zero, Set.indicator_apply, hG, hF0, norm_zero, ite_self]
          · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hx0)
              (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))), hG]
      _ ≤ ∏ p ∈ (u.sup id + 1).primesBelow, (1 - gHom p)⁻¹ :=
          sum_le_hasSum u (fun i _ => Set.indicator_nonneg
            (fun m _ => by rw [hG]; exact norm_nonneg _) i) hS3
      _ ≤ Real.exp (K * S) := hprod_le _
  -- reindexing the primes
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun k => ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩
      invFun := fun p => Nat.count Nat.Prime p.1
      left_inv := fun k => Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
      right_inv := fun p => Subtype.ext (Nat.nth_count p.2) }
  -- reindexing the products
  let E := Equiv.ofInjective (fun n : ℕ+ ↦ OMA.S_mo_429138.productValue r n) hUnique
  have hT : ∀ n : ℕ+, term (E n) = F n := by
    intro n
    show ((OMA.S_mo_429138.productValue r (n : ℕ) : ℝ) : ℂ) ^ (-s) = F n
    rw [hF, if_neg (PNat.pos n).ne']
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℂ, ∀ n, H n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) * F n :=
    ⟨_, fun _ => rfl⟩
  have hM : ∀ n : ℕ+, muTerm (E n) = H n := by
    intro n
    show ((ArithmeticFunction.moebius ((E.symm (E n) : ℕ+) : ℕ) : ℤ) : ℂ) * term (E n) = H n
    rw [E.symm_apply_apply, hT, hH]
  have hH0 : H 0 = 0 := by rw [hH, hF0, mul_zero]
  have hH1 : H 1 = 1 := by
    rw [hH, ArithmeticFunction.moebius_apply_one, hF1, Int.cast_one, one_mul]
  have hHmul : ∀ {m n : ℕ}, Nat.Coprime m n → H (m * n) = H m * H n := by
    intro m n hmn
    rw [hH, hH, hH, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, hFmul,
      Int.cast_mul]
    ring
  have hsumH : Summable (fun n => ‖H n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsumF
    rw [hH, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hloc : ∀ p : ℕ, p.Prime → ∑' j, H (p ^ j) = 1 - F p := by
    intro p hp
    have hsupp : ∀ j ∉ Finset.range 2, H (p ^ j) = 0 := by
      intro j hj
      have hj2 : 1 < j := by simpa using hj
      rw [hH, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega),
        Int.cast_zero, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hH1,
      hH, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul,
      ← sub_eq_add_neg]
  -- the series
  have hzeta : zeta = ∑' n, F n := by
    have h1 : ∑' n : ℕ+, term (E n) = zeta := E.tsum_eq term
    rw [← h1, ← tsum_pnat_eq_tsum_of_eq_zero hF0]
    exact tsum_congr fun n => hT n
  have hMu : ∑' a, muTerm a = ∑' n, H n := by
    have h1 : ∑' n : ℕ+, muTerm (E n) = ∑' a, muTerm a := E.tsum_eq muTerm
    rw [← h1, ← tsum_pnat_eq_tsum_of_eq_zero hH0]
    exact tsum_congr fun n => hM n
  have hs1 : Summable (fun a => ‖term a‖) := by
    have h4 : Summable (fun n : ℕ+ => ‖term (E n)‖) := by
      simp only [hT]
      exact hsumF.comp_injective PNat.coe_injective
    exact (E.summable_iff (f := fun a => ‖term a‖)).mp h4
  have hs2 : Summable (fun a => ‖muTerm a‖) := by
    have h4 : Summable (fun n : ℕ+ => ‖muTerm (E n)‖) := by
      simp only [hM]
      exact hsumH.comp_injective PNat.coe_injective
    exact (E.summable_iff (f := fun a => ‖muTerm a‖)).mp h4
  -- the products
  have hP1 : HasProd (fun k : ℕ => (1 - (r k : ℂ) ^ (-s))⁻¹) zeta := by
    rw [hzeta]
    have hE1 := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := fHom) hsumF
    have h2 := (e.hasProd_iff (f := fun p : Nat.Primes => (1 - fHom p)⁻¹)).mpr hE1
    have h3 : (fun k : ℕ => (1 - (r k : ℂ) ^ (-s))⁻¹) =
        (fun p : Nat.Primes => (1 - fHom p)⁻¹) ∘ e := by
      funext k
      show (1 - (r k : ℂ) ^ (-s))⁻¹ = (1 - F (Nat.nth Nat.Prime k))⁻¹
      rw [hFp _ (Nat.prime_nth_prime k), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [h3]
    exact h2
  have hP2 : HasProd (fun k : ℕ => 1 - (r k : ℂ) ^ (-s)) (∑' a, muTerm a) := by
    rw [hMu]
    have hE3 := EulerProduct.eulerProduct_hasProd (f := H) hH1 hHmul hsumH hH0
    have h2 := (e.hasProd_iff (f := fun p : Nat.Primes => ∑' j, H ((p : ℕ) ^ j))).mpr hE3
    have h3 : (fun k : ℕ => 1 - (r k : ℂ) ^ (-s)) =
        (fun p : Nat.Primes => ∑' j, H ((p : ℕ) ^ j)) ∘ e := by
      funext k
      show 1 - (r k : ℂ) ^ (-s) = ∑' j, H (Nat.nth Nat.Prime k ^ j)
      rw [hloc _ (Nat.prime_nth_prime k), hFp _ (Nat.prime_nth_prime k),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [h3]
    exact h2
  have hne : ∀ k : ℕ, (1 : ℂ) - (r k : ℂ) ^ (-s) ≠ 0 := by
    intro k h0
    have h1 : ‖(r k : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [hnorm _ (hrpos k)] at h1
    exact absurd h1 (Real.rpow_lt_one_of_one_lt_of_neg (hr k) (by linarith)).ne
  have hprod : HasProd (fun k : ℕ => (1 - (r k : ℂ) ^ (-s))⁻¹ * (1 - (r k : ℂ) ^ (-s)))
      (zeta * ∑' a, muTerm a) := hP1.mul hP2
  have hfun : (fun k : ℕ => (1 - (r k : ℂ) ^ (-s))⁻¹ * (1 - (r k : ℂ) ^ (-s))) =
      fun _ => 1 := by
    funext k
    exact inv_mul_cancel₀ (hne k)
  rw [hfun] at hprod
  have hone : zeta * ∑' a, muTerm a = 1 := hprod.unique hasProd_one
  exact ⟨hs1, hs2, hP1, hP2, left_ne_zero_of_mul_eq_one hone, eq_inv_of_mul_eq_one_right hone⟩
