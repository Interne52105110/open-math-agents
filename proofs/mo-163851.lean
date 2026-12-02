import OMAStatements.S_mo_163851
import Mathlib

/-!
For injective `z`, the sum of the inverses of the `b z k` is the coefficient of degree `m - 1` of
the constant polynomial `1`, written by Lagrange interpolation at the nodes `-z k`, so it is `0`;
when `z` is not injective, two coordinates of `b z` vanish. For `m = 3` every element of
`Allowed 3` is reached by an explicit `z` built from one complex square root. For `m = 4`, if the
inverses of the `b z k` are proportional to `(1, -1, 1, -1)`, the identities
`∑ z k ^ j / b z k = 0` for `j = 1, 2` give `z 0 + z 2 = z 1 + z 3` and
`z 0 ^ 2 + z 2 ^ 2 = z 1 ^ 2 + z 3 ^ 2`, hence `(z 0 - z 1) * (z 0 - z 3) = 0`, which contradicts
the injectivity of `z`.
-/

private lemma mo163851_mem_allowed_iff {m : ℕ} (β : Fin m → ℂ) :
    β ∈ OMA.S_mo_163851.Allowed m ↔
      ((∀ k, β k ≠ 0) ∧ ∑ k, (β k)⁻¹ = 0) ∨ ∃ p q, p ≠ q ∧ β p = 0 ∧ β q = 0 :=
  Iff.rfl

private lemma mo163851_b_ne_zero {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z)
    (k : Fin m) : OMA.S_mo_163851.b z k ≠ 0 := by
  rw [OMA.S_mo_163851.b]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj))

private lemma mo163851_b_eq_zero {m : ℕ} (z : Fin m → ℂ) {p q : Fin m} (hpq : p ≠ q)
    (h : z p = z q) : OMA.S_mo_163851.b z p = 0 := by
  rw [OMA.S_mo_163851.b]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)
    (sub_eq_zero.mpr h.symm)

private lemma mo163851_sum_inv_b {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℂ)
    (hz : Function.Injective z) : ∑ k, (OMA.S_mo_163851.b z k)⁻¹ = 0 := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hdeg : (1 : Polynomial ℂ).degree < ((Finset.univ : Finset (Fin m)).card : WithBot ℕ) := by
    rw [Polynomial.degree_one, ← WithBot.coe_zero, Nat.cast_withBot, WithBot.coe_lt_coe, hcard]
    omega
  have h : (1 : Polynomial ℂ).coeff ((Finset.univ : Finset (Fin m)).card - 1) =
      ∑ i, Polynomial.eval (-z i) (1 : Polynomial ℂ) /
        ∏ j ∈ Finset.univ.erase i, (-z i - -z j) :=
    Lagrange.coeff_eq_sum (s := Finset.univ) (v := fun i => -z i)
      (fun a _ c _ hac => hz (neg_inj.mp hac)) hdeg
  have hc : (1 : Polynomial ℂ).coeff ((Finset.univ : Finset (Fin m)).card - 1) = 0 := by
    rw [hcard, Polynomial.coeff_one, if_neg (by omega : ¬ (m - 1 = 0))]
  refine Eq.trans ?_ (h.symm.trans hc)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_one, one_div, OMA.S_mo_163851.b]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by ring

private lemma mo163851_range_sub (m : ℕ) (hm : 2 ≤ m) :
    Set.range (OMA.S_mo_163851.b (m := m)) ⊆ OMA.S_mo_163851.Allowed m := by
  rintro β ⟨z, rfl⟩
  by_cases hz : Function.Injective z
  · exact (mo163851_mem_allowed_iff _).mpr
      (Or.inl ⟨mo163851_b_ne_zero z hz, mo163851_sum_inv_b hm z hz⟩)
  · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hz
    exact (mo163851_mem_allowed_iff _).mpr
      (Or.inr ⟨p, q, hne, mo163851_b_eq_zero z hne hpq, mo163851_b_eq_zero z hne.symm hpq.symm⟩)

private lemma mo163851_b3 (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * (z 2 - z 0) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * (z 2 - z 1) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.S_mo_163851.b, h0, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  · rw [OMA.S_mo_163851.b, h1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
  · rw [OMA.S_mo_163851.b, h2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]

private lemma mo163851_b4 (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)) ∧
    OMA.S_mo_163851.b z 3 = (z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3)) := by
  have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OMA.S_mo_163851.b, h0,
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  · rw [OMA.S_mo_163851.b, h1,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  · rw [OMA.S_mo_163851.b, h2,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
  · rw [OMA.S_mo_163851.b, h3,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]

private lemma mo163851_alg4 (a b c d u0 u1 u2 u3 t : ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (H0 : (b - a) * ((c - a) * (d - a)) * u0 = 1)
    (H1 : (a - b) * ((c - b) * (d - b)) * u1 = 1)
    (H2 : (a - c) * ((b - c) * (d - c)) * u2 = 1)
    (H3 : (a - d) * ((b - d) * (c - d)) * u3 = 1)
    (e0 : 1 = t * u0) (e1 : -1 = t * u1) (e2 : 1 = t * u2) (e3 : -1 = t * u3) : False := by
  have hD : (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr had.symm))
      (sub_ne_zero.mpr hbc.symm)) (sub_ne_zero.mpr hbd.symm)) (sub_ne_zero.mpr hcd.symm)
  have E1 : (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) *
      (a - b + c - d) = 0 := by
    linear_combination
      ((b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)) *
        (a * e0 + b * e1 + c * e2 + d * e3) +
      t * (a * ((c - b) * (d - b) * (d - c)) * H0 - b * ((c - a) * (d - a) * (d - c)) * H1 +
        c * ((b - a) * (d - a) * (d - b)) * H2 - d * ((b - a) * (c - a) * (c - b)) * H3)
  have E2 : (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) *
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) = 0 := by
    linear_combination
      ((b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)) *
        (a ^ 2 * e0 + b ^ 2 * e1 + c ^ 2 * e2 + d ^ 2 * e3) +
      t * (a ^ 2 * ((c - b) * (d - b) * (d - c)) * H0 -
        b ^ 2 * ((c - a) * (d - a) * (d - c)) * H1 +
        c ^ 2 * ((b - a) * (d - a) * (d - b)) * H2 -
        d ^ 2 * ((b - a) * (c - a) * (c - b)) * H3)
  have F1 : a - b + c - d = 0 := (mul_eq_zero.mp E1).resolve_left hD
  have F2 : a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = 0 := (mul_eq_zero.mp E2).resolve_left hD
  have F3 : (a - b) * (a - d) = 0 := by
    linear_combination ((a - b + c - d - 2 * c) / 2) * F1 + (1 / 2) * F2
  rcases mul_eq_zero.mp F3 with h | h
  · exact hab (sub_eq_zero.mp h)
  · exact had (sub_eq_zero.mp h)

private lemma mo163851_no4 (z : Fin 4 → ℂ) (t : ℂ)
    (n0 : OMA.S_mo_163851.b z 0 ≠ 0) (n1 : OMA.S_mo_163851.b z 1 ≠ 0)
    (n2 : OMA.S_mo_163851.b z 2 ≠ 0) (n3 : OMA.S_mo_163851.b z 3 ≠ 0)
    (e0 : 1 = t * (OMA.S_mo_163851.b z 0)⁻¹) (e1 : -1 = t * (OMA.S_mo_163851.b z 1)⁻¹)
    (e2 : 1 = t * (OMA.S_mo_163851.b z 2)⁻¹) (e3 : -1 = t * (OMA.S_mo_163851.b z 3)⁻¹) :
    False := by
  have d01 : z 0 ≠ z 1 := fun h => n0 (mo163851_b_eq_zero z (by decide) h)
  have d02 : z 0 ≠ z 2 := fun h => n0 (mo163851_b_eq_zero z (by decide) h)
  have d03 : z 0 ≠ z 3 := fun h => n0 (mo163851_b_eq_zero z (by decide) h)
  have d12 : z 1 ≠ z 2 := fun h => n1 (mo163851_b_eq_zero z (by decide) h)
  have d13 : z 1 ≠ z 3 := fun h => n1 (mo163851_b_eq_zero z (by decide) h)
  have d23 : z 2 ≠ z 3 := fun h => n2 (mo163851_b_eq_zero z (by decide) h)
  obtain ⟨hb0, hb1, hb2, hb3⟩ := mo163851_b4 z
  rw [hb0] at n0 e0
  rw [hb1] at n1 e1
  rw [hb2] at n2 e2
  rw [hb3] at n3 e3
  exact mo163851_alg4 (z 0) (z 1) (z 2) (z 3) _ _ _ _ t d01 d02 d03 d12 d13 d23
    (mul_inv_cancel₀ n0) (mul_inv_cancel₀ n1) (mul_inv_cancel₀ n2) (mul_inv_cancel₀ n3)
    e0 e1 e2 e3

private lemma mo163851_mem_range3 (β : Fin 3 → ℂ) (x y w : ℂ)
    (h0 : (y - x) * (w - x) = β 0) (h1 : (x - y) * (w - y) = β 1)
    (h2 : (x - w) * (y - w) = β 2) : β ∈ Set.range (OMA.S_mo_163851.b (m := 3)) := by
  obtain ⟨e0, e1, e2⟩ := mo163851_b3 ![x, y, w]
  refine ⟨![x, y, w], funext fun k => ?_⟩
  fin_cases k
  · exact e0.trans h0
  · exact e1.trans h1
  · exact e2.trans h2

private lemma mo163851_zeros3 (β : Fin 3 → ℂ) (h : ∃ p q, p ≠ q ∧ β p = 0 ∧ β q = 0) :
    (β 0 = 0 ∧ β 1 = 0) ∨ (β 0 = 0 ∧ β 2 = 0) ∨ (β 1 = 0 ∧ β 2 = 0) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  have hcases : ∀ p q : Fin 3, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
      (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by decide
  rcases hcases p q hpq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inl ⟨hq, hp⟩
  · exact Or.inr (Or.inl ⟨hp, hq⟩)
  · exact Or.inr (Or.inl ⟨hq, hp⟩)
  · exact Or.inr (Or.inr ⟨hp, hq⟩)
  · exact Or.inr (Or.inr ⟨hq, hp⟩)

private lemma mo163851_allowed3_sub (β : Fin 3 → ℂ) (hβ : β ∈ OMA.S_mo_163851.Allowed 3) :
    β ∈ Set.range (OMA.S_mo_163851.b (m := 3)) := by
  rcases (mo163851_mem_allowed_iff β).mp hβ with ⟨hne, hs⟩ | hz
  · rw [Fin.sum_univ_three] at hs
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (β 0 + β 1)
    have h0i : β 0 * (β 0)⁻¹ = 1 := mul_inv_cancel₀ (hne 0)
    have h1i : β 1 * (β 1)⁻¹ = 1 := mul_inv_cancel₀ (hne 1)
    have h2i : β 2 * (β 2)⁻¹ = 1 := mul_inv_cancel₀ (hne 2)
    have hc : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
      linear_combination (β 0 * β 1 * β 2) * hs - (β 1 * β 2) * h0i - (β 0 * β 2) * h1i -
        (β 0 * β 1) * h2i
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h01 : β 0 * β 1 = 0 := by linear_combination hc - β 2 * hu
      exact mul_ne_zero (hne 0) (hne 1) h01
    have hi : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    have key : (u * u) * ((0 - β 0 * u⁻¹) * (u - β 0 * u⁻¹) - β 2) = 0 := by
      linear_combination (-β 0 * u ^ 2 + β 0 ^ 2 * (u * u⁻¹ + 1)) * hi + (β 0 + β 2) * hu - hc
    refine mo163851_mem_range3 β 0 u (β 0 * u⁻¹) ?_ ?_ ?_
    · linear_combination β 0 * hi
    · linear_combination (-β 0) * hi - hu
    · exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (mul_ne_zero hu0 hu0))
  · rcases mo163851_zeros3 β hz with h | h | h
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (β 2)
      refine mo163851_mem_range3 β s s 0 ?_ ?_ ?_
      · rw [h.1]; ring
      · rw [h.2]; ring
      · rw [hs]; ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (β 1)
      refine mo163851_mem_range3 β s 0 s ?_ ?_ ?_
      · rw [h.1]; ring
      · rw [hs]; ring
      · rw [h.2]; ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (β 0)
      refine mo163851_mem_range3 β 0 s s ?_ ?_ ?_
      · rw [hs]; ring
      · rw [h.1]; ring
      · rw [h.2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  refine ⟨fun m hm z hz => ⟨mo163851_b_ne_zero z hz, mo163851_sum_inv_b hm z hz⟩,
    mo163851_range_sub, ?_, ?_, ?_⟩
  · exact Set.Subset.antisymm (mo163851_range_sub 3 (by norm_num))
      fun β hβ => mo163851_allowed3_sub β hβ
  · rintro ⟨z, t, hz, h⟩
    exact mo163851_no4 z t (mo163851_b_ne_zero z hz 0) (mo163851_b_ne_zero z hz 1)
      (mo163851_b_ne_zero z hz 2) (mo163851_b_ne_zero z hz 3) (h 0) (h 1) (h 2) (h 3)
  · rintro ⟨z, hz⟩
    have e0 : OMA.S_mo_163851.b z 0 = 1 := congrFun hz 0
    have e1 : OMA.S_mo_163851.b z 1 = -1 := congrFun hz 1
    have e2 : OMA.S_mo_163851.b z 2 = 1 := congrFun hz 2
    have e3 : OMA.S_mo_163851.b z 3 = -1 := congrFun hz 3
    refine mo163851_no4 z 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [e0]; norm_num
    · rw [e1]; norm_num
    · rw [e2]; norm_num
    · rw [e3]; norm_num
    · rw [e0]; norm_num
    · rw [e1]; norm_num
    · rw [e2]; norm_num
    · rw [e3]; norm_num
