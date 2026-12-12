import OMAStatements.S_mo_331734
import Mathlib

/-!
The coefficients of `((X + C c)^e)⁻¹` are computed from `invOneSubPow` by rescaling:
the `m`-th one is `c^(-e) (-c⁻¹)^m binom(e - 1 + m, e - 1)`.
For two points the residue vanishes iff `p` divides `binom(e₀ + e₁ - 2, e₁ - 1)`, which (both
`eᵢ - 1 < p`) happens iff `p ≤ e₀ + e₁ - 2`.
For `e = (2,2,2,4)` the residues at the three double poles are, up to nonzero factors,
`∑_{i ≠ j} eᵢ / (P_j - P_i)`; combining them with weights `P_j - P_3` gives `18 = 0`, impossible
in characteristic `5`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  have hcoef : ∀ (c : k) (e m : ℕ), c ≠ 0 → 0 < e →
      PowerSeries.coeff m (((PowerSeries.X + PowerSeries.C c) ^ e)⁻¹ : PowerSeries k) =
        c⁻¹ ^ e * ((-c⁻¹) ^ m * (((e - 1 + m).choose (e - 1) : ℕ) : k)) := by
    intro c e m hc he
    have hXc : (PowerSeries.X + PowerSeries.C c : PowerSeries k) =
        PowerSeries.C c * PowerSeries.rescale (-c⁻¹) (1 - PowerSeries.X) := by
      rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ hc, map_neg, map_one]
      ring
    have hcc : PowerSeries.constantCoeff
        ((PowerSeries.X + PowerSeries.C c : PowerSeries k) ^ e) ≠ 0 := by
      rw [map_pow, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
      exact pow_ne_zero _ hc
    have hinv : ((PowerSeries.X + PowerSeries.C c : PowerSeries k) ^ e)⁻¹ =
        PowerSeries.C (c⁻¹ ^ e) *
          PowerSeries.rescale (-c⁻¹) (PowerSeries.invOneSubPow k e).val := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one hcc, hXc, mul_pow, ← map_pow, ← map_pow]
      calc _ = PowerSeries.C (c⁻¹ ^ e * c ^ e) * PowerSeries.rescale (-c⁻¹)
            ((PowerSeries.invOneSubPow k e).val * (PowerSeries.invOneSubPow k e).inv) := by
            rw [map_mul, map_mul, PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
            ring
        _ = 1 := by
            rw [(PowerSeries.invOneSubPow k e).val_inv, map_one, ← mul_pow, inv_mul_cancel₀ hc,
              one_pow, map_one, mul_one]
    rw [hinv, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos k e he, PowerSeries.coeff_mk]
  have hm0 : ∀ f g : PowerSeries k,
      PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
    intro f g
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  have hm1 : ∀ f g : PowerSeries k, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
    intro f g
    rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl]
    exact Finset.sum_pair (by decide)
  have hc0 : ∀ (c : k) (e : ℕ), c ≠ 0 → 0 < e →
      PowerSeries.coeff 0 (((PowerSeries.X + PowerSeries.C c) ^ e)⁻¹ : PowerSeries k) = c⁻¹ ^ e := by
    intro c e hc he
    rw [hcoef c e 0 hc he, pow_zero, add_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
  have hc1 : ∀ (c : k) (e : ℕ), c ≠ 0 → 0 < e →
      PowerSeries.coeff 1 (((PowerSeries.X + PowerSeries.C c) ^ e)⁻¹ : PowerSeries k) =
        -((e : k) * c⁻¹ ^ (e + 1)) := by
    intro c e hc he
    rw [hcoef c e 1 hc he, Nat.choose_succ_self_right, Nat.sub_add_cancel he]
    ring
  have hF2 : ∀ (e : Fin 2 → ℕ) (P : Fin 2 → k) (j l : Fin 2), Finset.univ.erase j = {l} →
      P j ≠ P l → 0 < e l →
      OMA.S_mo_331734.res e P j = (P j - P l)⁻¹ ^ e l * ((-(P j - P l)⁻¹) ^ (e j - 1) *
        (((e l - 1 + (e j - 1)).choose (e l - 1) : ℕ) : k)) := by
    intro e P j l h1 hne hel
    rw [OMA.S_mo_331734.res, h1, Finset.prod_singleton]
    exact hcoef _ _ _ (sub_ne_zero.mpr hne) hel
  have hR : ∀ (E : Fin 4 → ℕ) (P : Fin 4 → k) (j a b c : Fin 4) (ea eb ec : ℕ),
      Finset.univ.erase j = {a, b, c} → a ∉ ({b, c} : Finset (Fin 4)) → b ≠ c → E j = 2 →
      E a = ea → E b = eb → E c = ec → 0 < ea → 0 < eb → 0 < ec →
      P j ≠ P a → P j ≠ P b → P j ≠ P c →
      OMA.S_mo_331734.res E P j = -((P j - P a)⁻¹ ^ ea * (P j - P b)⁻¹ ^ eb *
        (P j - P c)⁻¹ ^ ec * ((ea : k) * (P j - P a)⁻¹ + (eb : k) * (P j - P b)⁻¹ +
          (ec : k) * (P j - P c)⁻¹)) := by
    intro E P j a b c ea eb ec h1 ha hbc hj hea heb hec pa pb pc na nb nc
    have hA := sub_ne_zero.mpr na
    have hB := sub_ne_zero.mpr nb
    have hC := sub_ne_zero.mpr nc
    rw [OMA.S_mo_331734.res, h1, hj, Finset.prod_insert ha, Finset.prod_insert (by simpa using hbc),
      Finset.prod_singleton, hea, heb, hec, show (2 - 1 : ℕ) = 1 from rfl, hm1, hm1, hm0,
      hc0 _ _ hA pa, hc1 _ _ hA pa, hc0 _ _ hB pb, hc1 _ _ hB pb, hc0 _ _ hC pc, hc1 _ _ hC pc]
    ring
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨h0a, h0b⟩ := he 0
    obtain ⟨h1a, h1b⟩ := he 1
    have hpos0 : 0 < e 0 := by omega
    have hpos1 : 0 < e 1 := by omega
    constructor
    · rintro ⟨P, hP, hres⟩
      have hne : P 0 ≠ P 1 := hP.ne (by decide)
      have h0 := hres 0
      rw [hF2 e P 0 1 (by decide) hne hpos1] at h0
      have hc : P 0 - P 1 ≠ 0 := sub_ne_zero.mpr hne
      have hch : (((e 1 - 1 + (e 0 - 1)).choose (e 1 - 1) : ℕ) : k) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (pow_ne_zero _ (inv_ne_zero hc))
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hc)))
          · exact h
      rw [CharP.cast_eq_zero_iff k p] at hch
      by_contra hlt
      rw [not_le] at hlt
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp
        (Nat.Prime.coprime_choose_of_lt (a := e 1 - 1) (b := e 1 - 1 + (e 0 - 1)) hp
          (by omega) (by omega)) hch
    · intro hsum
      have hne : (![0, 1] : Fin 2 → k) 0 ≠ ![0, 1] 1 := by simp
      refine ⟨![0, 1], ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij hne.symm
        · rfl
      · rw [hF2 _ _ 0 1 (by decide) hne hpos1, (CharP.cast_eq_zero_iff k p _).mpr
          (Nat.Prime.dvd_choose_add (a := e 1 - 1) (b := e 0 - 1) hp (by omega) (by omega)
            (by omega)), mul_zero, mul_zero]
      · rw [hF2 _ _ 1 0 (by decide) hne.symm hpos0, (CharP.cast_eq_zero_iff k p _).mpr
          (Nat.Prime.dvd_choose_add (a := e 0 - 1) (b := e 1 - 1) hp (by omega) (by omega)
            (by omega)), mul_zero, mul_zero]
  · intro hp5
    subst hp5
    refine ⟨by norm_num, ?_⟩
    rintro ⟨P, hP, hres⟩
    have n01 : P 0 ≠ P 1 := hP.ne (by decide)
    have n02 : P 0 ≠ P 2 := hP.ne (by decide)
    have n03 : P 0 ≠ P 3 := hP.ne (by decide)
    have n12 : P 1 ≠ P 2 := hP.ne (by decide)
    have n13 : P 1 ≠ P 3 := hP.ne (by decide)
    have n23 : P 2 ≠ P 3 := hP.ne (by decide)
    have hz : ∀ a b c : k, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ x y z : ℕ, a⁻¹ ^ x * b⁻¹ ^ y * c⁻¹ ^ z ≠ 0 :=
      fun a b c ha hb hc x y z => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha))
        (pow_ne_zero _ (inv_ne_zero hb))) (pow_ne_zero _ (inv_ne_zero hc))
    have S0 := hres 0
    have S1 := hres 1
    have S2 := hres 2
    rw [hR ![2, 2, 2, 4] P 0 1 2 3 2 2 4 (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) n01 n02 n03] at S0
    rw [hR ![2, 2, 2, 4] P 1 0 2 3 2 2 4 (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) n01.symm n12 n13] at S1
    rw [hR ![2, 2, 2, 4] P 2 0 1 3 2 2 4 (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) n02.symm n12.symm n23] at S2
    have T0 := (mul_eq_zero.mp (neg_eq_zero.mp S0)).resolve_left
      (hz _ _ _ (sub_ne_zero.mpr n01) (sub_ne_zero.mpr n02) (sub_ne_zero.mpr n03) 2 2 4)
    have T1 := (mul_eq_zero.mp (neg_eq_zero.mp S1)).resolve_left
      (hz _ _ _ (sub_ne_zero.mpr n01.symm) (sub_ne_zero.mpr n12) (sub_ne_zero.mpr n13) 2 2 4)
    have T2 := (mul_eq_zero.mp (neg_eq_zero.mp S2)).resolve_left
      (hz _ _ _ (sub_ne_zero.mpr n02.symm) (sub_ne_zero.mpr n12.symm) (sub_ne_zero.mpr n23) 2 2 4)
    have r : ∀ a b : k, (b - a)⁻¹ = -(a - b)⁻¹ := fun a b => by rw [neg_inv, neg_sub]
    rw [r (P 0) (P 1)] at T1
    rw [r (P 0) (P 2), r (P 1) (P 2)] at T2
    simp only [Nat.cast_ofNat] at T0 T1 T2
    have I01 := mul_inv_cancel₀ (sub_ne_zero.mpr n01)
    have I02 := mul_inv_cancel₀ (sub_ne_zero.mpr n02)
    have I03 := mul_inv_cancel₀ (sub_ne_zero.mpr n03)
    have I12 := mul_inv_cancel₀ (sub_ne_zero.mpr n12)
    have I13 := mul_inv_cancel₀ (sub_ne_zero.mpr n13)
    have I23 := mul_inv_cancel₀ (sub_ne_zero.mpr n23)
    have h18 : (18 : k) = 0 := by
      linear_combination (P 0 - P 3) * T0 + (P 1 - P 3) * T1 + (P 2 - P 3) * T2 - 2 * I01 -
        2 * I02 - 2 * I12 - 4 * I03 - 4 * I13 - 4 * I23
    have h18' : ((18 : ℕ) : k) = 0 := by exact_mod_cast h18
    rw [CharP.cast_eq_zero_iff k 5] at h18'
    omega
