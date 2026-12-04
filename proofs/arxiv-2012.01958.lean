import OMAStatements.S_arxiv_2012_01958
import Mathlib

/-!
The action on a monomial multiplies it by `e ^ (w . s)`, so a polynomial is invariant iff every
monomial of its support is, i.e. `d` divides `w . s`. The invariant monomials of degree `d` lie in
the invariant subalgebra (an intersection of equalizers). Conversely an invariant monomial has
degree `j * d`; by Erdos-Ginzburg-Ziv applied to its multiset of variables one splits off an
invariant monomial of degree `d` and concludes by induction on `j`.
-/

open OMA.S_arxiv_2012_01958 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main := by
  intro k _ n d e α _ _ he _ _ _
  have hA : ∀ (w : Fin (n + 1) → ℕ) (s : Fin (n + 1) →₀ ℕ) (c : k),
      diagAct e w (monomial s c) = monomial s (c * e ^ ∑ i, w i * s i) := by
    intro w s c
    have hp : ∀ i, (C (e ^ w i) * X i : MvPolynomial (Fin (n + 1)) k) ^ s i
        = C (e ^ (w i * s i)) * X i ^ s i := fun i => by rw [mul_pow, ← C_pow, ← pow_mul]
    unfold diagAct
    rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [hp]
    rw [Finset.prod_mul_distrib,
      ← map_prod (C : k →+* MvPolynomial (Fin (n + 1)) k) (fun i => e ^ (w i * s i)) Finset.univ,
      Finset.prod_pow_eq_pow_sum, algebraMap_eq, C_mul, mul_assoc]
  have hcoeff : ∀ (w : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) k) (s : Fin (n + 1) →₀ ℕ),
      coeff s (diagAct e w p) = coeff s p * e ^ ∑ i, w i * s i := by
    intro w p s
    conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
    simp only [hA, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, zero_mul]
  have hB : ∀ (w : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) k), diagAct e w p = p →
      ∀ s ∈ p.support, d ∣ ∑ i, w i * s i := by
    intro w p hp s hs
    have h1 := hcoeff w p s
    rw [hp] at h1
    rw [← he.pow_eq_one_iff_dvd]
    exact mul_left_cancel₀ (mem_support_iff.mp hs) (h1.symm.trans (mul_one _).symm)
  have hgen : ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ Algebra.adjoin k {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
            m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} := fun s hs hd =>
    Algebra.subset_adjoin ⟨s, rfl, hs, by rw [hA, (he.pow_eq_one_iff_dvd _).mpr hd, one_mul]⟩
  have key : ∀ j : ℕ, ∀ s : Fin (n + 1) →₀ ℕ, ∑ i, s i = j * d → d ∣ ∑ i, α i * s i →
      monomial s (1 : k) ∈ Algebra.adjoin k {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
            m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} := by
    intro j
    induction j with
    | zero =>
      intro s hs _
      rw [zero_mul, Finset.sum_eq_zero_iff] at hs
      have h0 : s = 0 := Finsupp.ext fun i => hs i (Finset.mem_univ i)
      rw [h0]
      exact Subalgebra.one_mem _
    | succ j ih =>
      intro s hs hd
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hgen s (by rw [hs, zero_add, one_mul]) hd
      · obtain ⟨T, hTs, hTc, hTd⟩ := Int.erdos_ginzburg_ziv
          (s := Finset.univ.sigma fun i : Fin (n + 1) => Finset.range (s i)) (n := d)
          (fun x => (α x.1 : ℤ)) (by
            rw [Finset.card_sigma]
            simp only [Finset.card_range]
            have : 2 * d ≤ (j + 1) * d := Nat.mul_le_mul_right d (by omega)
            omega)
        let t : Fin (n + 1) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun i => (T.filter fun x => x.1 = i).card
        have ht : ∀ i, t i = (T.filter fun x => x.1 = i).card := fun i => rfl
        have hts : t ≤ s := fun i => by
          rw [ht]
          calc (T.filter fun x => x.1 = i).card ≤ (Finset.range (s i)).card := by
                apply Finset.card_le_card_of_injOn (fun x => x.2)
                · intro x hx
                  have hx' := Finset.mem_filter.mp hx
                  have := (Finset.mem_sigma.mp (hTs hx'.1)).2
                  rw [hx'.2] at this
                  exact this
                · intro x hx y hy hxy
                  have hx' := (Finset.mem_filter.mp hx).2
                  have hy' := (Finset.mem_filter.mp hy).2
                  exact Sigma.ext (hx'.trans hy'.symm) (heq_of_eq hxy)
            _ = s i := Finset.card_range _
        have hsumt : ∑ i, t i = d := by
          simp only [ht]
          rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ x.1)]
          exact hTc
        have hαt : ((∑ i, α i * t i : ℕ) : ℤ) = ∑ x ∈ T, (α x.1 : ℤ) := by
          rw [← Finset.sum_fiberwise T (fun x => x.1)]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, nsmul_eq_mul, ht, mul_comm]
        have hdt : d ∣ ∑ i, α i * t i := by
          have h2 : (d : ℤ) ∣ ((∑ i, α i * t i : ℕ) : ℤ) := by rw [hαt]; exact hTd
          exact Int.natCast_dvd_natCast.mp h2
        obtain ⟨u, hu⟩ : ∃ u, t + u = s := ⟨s - t, add_tsub_cancel_of_le hts⟩
        have hs2 : ∑ i, s i = ∑ i, t i + ∑ i, u i := by
          rw [← hu]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        have hα2 : ∑ i, α i * s i = ∑ i, α i * t i + ∑ i, α i * u i := by
          rw [← hu]
          simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have husum : ∑ i, u i = j * d := by
          rw [Nat.succ_mul] at hs
          linarith
        have hdu : d ∣ ∑ i, α i * u i := (Nat.dvd_add_right hdt).mp (hα2 ▸ hd)
        have hm : monomial s (1 : k) = monomial t 1 * monomial u 1 := by
          rw [monomial_mul, hu, one_mul]
        rw [hm]
        exact Subalgebra.mul_mem _ (hgen t hsumt hdt) (ih u husum hdu)
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    rw [SetLike.mem_coe, p.as_sum]
    refine Subalgebra.sum_mem _ fun s hs => ?_
    have h3 := hB _ p h2 s hs
    simp only [one_mul] at h3
    obtain ⟨j, hj⟩ := h3
    rw [← mul_one (coeff s p), ← smul_eq_mul, ← smul_monomial]
    exact Subalgebra.smul_mem _ (key j s (by rw [hj, mul_comm]) (hB α p h1 s hs)) _
  · intro hp
    rw [SetLike.mem_coe] at hp
    have hle : Algebra.adjoin k {m : MvPolynomial (Fin (n + 1)) k | ∃ s : Fin (n + 1) →₀ ℕ,
            m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m} ≤
        AlgHom.equalizer (diagAct e α) (AlgHom.id k _) ⊓
          AlgHom.equalizer (diagAct e fun _ => 1) (AlgHom.id k _) := by
      refine Algebra.adjoin_le ?_
      rintro m ⟨s, rfl, hs, hm⟩
      refine ⟨hm, ?_⟩
      change diagAct e (fun _ => 1) (monomial s (1 : k)) = monomial s 1
      rw [hA]
      simp only [one_mul]
      rw [hs, he.pow_eq_one]
    have h := hle hp
    exact ⟨h.1, h.2⟩
