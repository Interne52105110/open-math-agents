import OMAStatements.S_mo_423536
import Mathlib

/-!
The ring identities are polynomial identities in the coordinates (`ring`). The reduced norm
is positive definite since `4 nrd = (2a+d)^2 + (2b+d)^2 + (2c+d)^2 + d^2`. The statements about
norms 1 and 3 reduce, after bounding the coordinates, to finite checks done by `decide +kernel`.
Divisibility by `1 + i` is handled modulo 2. The divisor-sum facts are proved through
`Nat.divisors`, using that the odd-divisor sum is a Dirichlet convolution of a multiplicative
function with `ζ`.
-/

open OMA.S_mo_423536 in
theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  -- ring identities
  have hA : ∀ p q r : Hurwitz, hmul (hmul p q) r = hmul p (hmul q r) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    simp only [hmul]
    congr 1 <;> ring
  have hOne' : ∀ q : Hurwitz, hmul hOne q = q ∧ hmul q hOne = q := by
    rintro ⟨a0, a1, a2, a3⟩
    constructor
    · simp only [hmul, hOne]
      congr 1 <;> ring
    · simp only [hmul, hOne]
      congr 1 <;> ring
  have hC : ∀ q : Hurwitz,
      hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
    rintro ⟨a0, a1, a2, a3⟩
    constructor
    · simp only [hmul, hconj, nrd]
      congr 1 <;> ring
    · simp only [hmul, hconj, nrd]
      congr 1 <;> ring
  have hNm : ∀ p q : Hurwitz, nrd (hmul p q) = nrd p * nrd q := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    simp only [nrd, hmul]
    ring
  have hNconj : ∀ q : Hurwitz, nrd (hconj q) = nrd q := by
    rintro ⟨a0, a1, a2, a3⟩
    simp only [nrd, hconj]
    ring
  have hPos : ∀ q : Hurwitz, 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
    rintro ⟨a, b, c, d⟩
    simp only [nrd, hZero, Hurwitz.mk.injEq]
    refine ⟨by nlinarith [sq_nonneg (2*a+d), sq_nonneg (2*b+d), sq_nonneg (2*c+d),
      sq_nonneg d], ?_⟩
    constructor
    · intro h
      have h1 : (2*a+d)^2 + (2*b+d)^2 + (2*c+d)^2 + d^2 = 0 := by linear_combination 4 * h
      have hd2 : d ^ 2 = 0 := by
        nlinarith [sq_nonneg (2*a+d), sq_nonneg (2*b+d), sq_nonneg (2*c+d), sq_nonneg d]
      have hd : d = 0 := pow_eq_zero_iff two_ne_zero |>.mp hd2
      subst hd
      have ha2 : (2*a+0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2*a+0), sq_nonneg (2*b+0), sq_nonneg (2*c+0)]
      have hb2 : (2*b+0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2*a+0), sq_nonneg (2*b+0), sq_nonneg (2*c+0)]
      have hc2 : (2*c+0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2*a+0), sq_nonneg (2*b+0), sq_nonneg (2*c+0)]
      have ha := pow_eq_zero_iff two_ne_zero |>.mp ha2
      have hb := pow_eq_zero_iff two_ne_zero |>.mp hb2
      have hc := pow_eq_zero_iff two_ne_zero |>.mp hc2
      refine ⟨by omega, by omega, by omega, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ring
  have hCancel : ∀ q u v : Hurwitz, 0 < nrd q → hmul u q = hmul v q → u = v := by
    rintro q ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ hq h
    have h2 := congrArg (fun x => hmul x (hconj q)) h
    rw [hA, hA, (hC q).1] at h2
    have hN : nrd q ≠ 0 := ne_of_gt hq
    have e0 : u0 * nrd q = v0 * nrd q := by
      have := congrArg Hurwitz.x0 h2
      simp only [hmul] at this
      linarith
    have e1 : u1 * nrd q = v1 * nrd q := by
      have := congrArg Hurwitz.x1 h2
      simp only [hmul] at this
      linarith
    have e2 : u2 * nrd q = v2 * nrd q := by
      have := congrArg Hurwitz.x2 h2
      simp only [hmul] at this
      linarith
    have e3 : u3 * nrd q = v3 * nrd q := by
      have := congrArg Hurwitz.x3 h2
      simp only [hmul] at this
      linarith
    obtain rfl := mul_right_cancel₀ hN e0
    obtain rfl := mul_right_cancel₀ hN e1
    obtain rfl := mul_right_cancel₀ hN e2
    obtain rfl := mul_right_cancel₀ hN e3
    rfl
  have finj : ∀ p q : Hurwitz,
      (p.x0, p.x1, p.x2, p.x3) = (q.x0, q.x1, q.x2, q.x3) → p = q := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  -- bounds from a sum of squares
  have sqb2 : ∀ x : ℤ, x ^ 2 ≤ 8 → -2 ≤ x ∧ x ≤ 2 := by
    intro x hx
    constructor
    · by_contra hc
      have h4 : x ≤ -3 := by omega
      nlinarith
    · by_contra hc
      have h4 : 3 ≤ x := by omega
      nlinarith
  have sqb3 : ∀ x : ℤ, x ^ 2 ≤ 15 → -3 ≤ x ∧ x ≤ 3 := by
    intro x hx
    constructor
    · by_contra hc
      have h4 : x ≤ -4 := by omega
      nlinarith
    · by_contra hc
      have h4 : 4 ≤ x := by omega
      nlinarith
  -- units
  have allU : ∀ u ∈ hurwitzUnits, nrd u = 1 := by decide
  have fin1 : ∀ a ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ b ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      ∀ c ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ d ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      a*a + b*b + c*c + d*d + (a+b+c)*d = 1 →
        ∃ u ∈ hurwitzUnits, (a, b, c, d) = (u.x0, u.x1, u.x2, u.x3) := by
    decide +kernel
  have hUnits : ∀ q : Hurwitz, nrd q = 1 ↔ q ∈ hurwitzUnits := by
    intro q
    constructor
    · obtain ⟨a, b, c, d⟩ := q
      intro h
      simp only [nrd] at h
      have key : (2*a+d)^2 + (2*b+d)^2 + (2*c+d)^2 + d^2 = 4 := by linear_combination 4 * h
      have bd := sqb2 d (by nlinarith [sq_nonneg (2*a+d), sq_nonneg (2*b+d), sq_nonneg (2*c+d)])
      have ba := sqb2 (2*a+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*b+d), sq_nonneg (2*c+d)])
      have bb := sqb2 (2*b+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*a+d), sq_nonneg (2*c+d)])
      have bc := sqb2 (2*c+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*b+d), sq_nonneg (2*a+d)])
      have ha : a ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by simp; omega
      have hb : b ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by simp; omega
      have hc : c ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by simp; omega
      have hd : d ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by simp; omega
      obtain ⟨u, hu, he⟩ := fin1 a ha b hb c hc d hd h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact hu
    · intro h
      exact allU q h
  -- divisibility by pi
  have hz : ∀ x y z w : ZMod 2,
      x*x + y*y + z*z + w*w + (x+y+z)*w = 0 → w = 0 ∧ x + y + z = 0 := by decide
  have hEven : ∀ q : Hurwitz, nrd q % 2 = 0 ↔ ∃ q' : Hurwitz, q = hmul q' hPi := by
    intro q
    constructor
    · obtain ⟨a, b, c, d⟩ := q
      intro h
      simp only [nrd] at h
      have h2 : ((a*a + b*b + c*c + d*d + (a+b+c)*d : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_of_emod_eq_zero h
      push_cast at h2
      obtain ⟨hw, hs⟩ := hz _ _ _ _ h2
      have hd2 : ((2 : ℕ) : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mp hw
      have hs2 : ((2 : ℕ) : ℤ) ∣ a + b + c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hs
      obtain ⟨e, he⟩ := hd2
      obtain ⟨f, hf⟩ := hs2
      push_cast at he hf
      refine ⟨⟨a + b - f, b - f - e, -e, 2*f - a - b + 2*e⟩, ?_⟩
      simp only [hmul, hPi]
      congr 1 <;> omega
    · rintro ⟨q', rfl⟩
      rw [hNm, show nrd hPi = 2 by decide]
      omega
  -- norm 3
  have hr3 : ∀ r ∈ norm3Reps, nrd r = 3 := by decide
  have fin3 : ∀ a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ), ∀ b ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ),
      ∀ c ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ), ∀ d ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ),
      a*a + b*b + c*c + d*d + (a+b+c)*d = 3 →
        ∃ u ∈ hurwitzUnits, ∃ r ∈ norm3Reps,
          (a, b, c, d) = ((hmul u r).x0, (hmul u r).x1, (hmul u r).x2, (hmul u r).x3) := by
    decide +kernel
  have fw : ∀ w ∈ hurwitzUnits, ∀ r₁ ∈ norm3Reps, ∀ r₂ ∈ norm3Reps,
      ((hmul w r₁).x0, (hmul w r₁).x1, (hmul w r₁).x2, (hmul w r₁).x3) =
        (r₂.x0, r₂.x1, r₂.x2, r₂.x3) →
      (r₁.x0, r₁.x1, r₁.x2, r₁.x3) = (r₂.x0, r₂.x1, r₂.x2, r₂.x3) := by
    decide +kernel
  have h3iff : ∀ q : Hurwitz, nrd q = 3 ↔
      ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r := by
    intro q
    constructor
    · obtain ⟨a, b, c, d⟩ := q
      intro h
      simp only [nrd] at h
      have key : (2*a+d)^2 + (2*b+d)^2 + (2*c+d)^2 + d^2 = 12 := by linear_combination 4 * h
      have bd := sqb3 d (by nlinarith [sq_nonneg (2*a+d), sq_nonneg (2*b+d), sq_nonneg (2*c+d)])
      have ba := sqb3 (2*a+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*b+d), sq_nonneg (2*c+d)])
      have bb := sqb3 (2*b+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*a+d), sq_nonneg (2*c+d)])
      have bc := sqb3 (2*c+d) (by nlinarith [sq_nonneg d, sq_nonneg (2*b+d), sq_nonneg (2*a+d)])
      have ha : a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by simp; omega
      have hb : b ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by simp; omega
      have hc : c ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by simp; omega
      have hd : d ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by simp; omega
      obtain ⟨u, hu, r, hr, he⟩ := fin3 a ha b hb c hc d hd h
      refine ⟨u, hu, r, hr, ?_⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      rfl
    · rintro ⟨u, hu, r, hr, rfl⟩
      rw [hNm, allU u hu, hr3 r hr, one_mul]
  have h3uniq : ∀ u₁ u₂ r₁ r₂ : Hurwitz,
      u₁ ∈ hurwitzUnits → u₂ ∈ hurwitzUnits → r₁ ∈ norm3Reps → r₂ ∈ norm3Reps →
      hmul u₁ r₁ = hmul u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂ := by
    intro u₁ u₂ r₁ r₂ hu₁ hu₂ hr₁ hr₂ h
    have n1 : nrd u₁ = 1 := allU u₁ hu₁
    have n2 : nrd u₂ = 1 := allU u₂ hu₂
    have hw : hmul (hmul (hconj u₂) u₁) r₁ = r₂ := by
      have := congrArg (hmul (hconj u₂)) h
      rw [← hA, ← hA, (hC u₂).2, n2] at this
      rw [this]
      exact (hOne' r₂).1
    have hwU : hmul (hconj u₂) u₁ ∈ hurwitzUnits := by
      apply (hUnits _).mp
      simp only [hNm, hNconj, n1, n2, mul_one]
    have hrr : r₁ = r₂ := finj _ _ (fw _ hwU r₁ hr₁ r₂ hr₂ (by rw [hw]))
    subst hrr
    refine ⟨hCancel r₁ u₁ u₂ (by rw [hr3 r₁ hr₁]; norm_num) h, rfl⟩
  -- divisor sums
  have aux : ∀ (n : ℕ) (f : ℕ → ℕ) (k : ℕ),
      sumDivsAux n f k = ∑ d ∈ Finset.Ico 1 (k + 1), if n % d = 0 then f d else 0 := by
    intro n f k
    induction k with
    | zero => simp [sumDivsAux]
    | succ k ih =>
      rw [sumDivsAux, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
  have hS : ∀ (n : ℕ) (f : ℕ → ℕ), sumDivs n f = ∑ d ∈ n.divisors, f d := by
    intro n f
    rw [sumDivs, aux, Nat.divisors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    exact if_congr (Nat.dvd_iff_mod_eq_zero ..).symm rfl rfl
  have s1 : ∀ m : ℕ, 1 ≤ m → sigma1Odd (2 * m) = sigma1Odd m := by
    intro m hm
    simp only [sigma1Odd, hS]
    symm
    apply Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl))
    intro x hx hnx
    show (if x % 2 = 1 then x else 0) = 0
    rw [if_neg]
    intro hodd
    apply hnx
    rw [Nat.mem_divisors] at hx ⊢
    have hc : Nat.Coprime x 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact ⟨hc.dvd_of_dvd_mul_left hx.1, by omega⟩
  have s2 : ∀ n : ℕ, n % 2 = 1 → sigma1Odd n = sigma1 n := by
    intro n hn
    simp only [sigma1Odd, sigma1, hS]
    apply Finset.sum_congr rfl
    intro d hd
    show (if d % 2 = 1 then d else 0) = d
    rw [if_pos]
    rw [Nat.mem_divisors] at hd
    exact Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr hn) hd.1)
  have e1 : ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ (2 * m).divisors, (if d % 2 = 1 then 0 else d) = 2 * ∑ d ∈ m.divisors, d := by
    intro m hm
    rw [Finset.mul_sum]
    have himg : (m.divisors.image (fun e => 2 * e)) ⊆ (2 * m).divisors := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      rw [Nat.mem_divisors] at he ⊢
      exact ⟨Nat.mul_dvd_mul_left 2 he.1, by omega⟩
    rw [← Finset.sum_subset himg ?_, Finset.sum_image (by intro x _ y _ hxy; have h2 : 2 * x = 2 * y := hxy; omega)]
    · apply Finset.sum_congr rfl
      intro e _
      show (if 2 * e % 2 = 1 then 0 else 2 * e) = 2 * e
      rw [if_neg (by omega)]
    · intro x hx hnx
      show (if x % 2 = 1 then 0 else x) = 0
      rw [if_pos]
      by_contra hodd
      apply hnx
      obtain ⟨k, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Finset.mem_image]
      refine ⟨k, ?_, rfl⟩
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hx.1, by omega⟩
  have s3 : ∀ m : ℕ, 1 ≤ m → sigma1Odd (2 * m) + 2 * sigma1 m = sigma1 (2 * m) := by
    intro m hm
    simp only [sigma1Odd, sigma1, hS]
    rw [← e1 m hm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hp : d % 2 = 1 <;> simp [hp]
  have s4 : ∀ k : ℕ, sigma1Odd (2 ^ k) = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ', s1 _ Nat.one_le_two_pow, ih]
  obtain ⟨gA, hgA⟩ : ∃ gA : ArithmeticFunction ℕ, ∀ d, gA d = if d % 2 = 1 then d else 0 :=
    ⟨⟨fun d => if d % 2 = 1 then d else 0, rfl⟩, fun _ => rfl⟩
  have hgM : gA.IsMultiplicative := by
    refine ⟨by simp [hgA], ?_⟩
    intro m n _
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp [hgA, Nat.mul_mod, hm, hn]
  have hGm := hgM.mul ArithmeticFunction.isMultiplicative_zeta
  have hG : ∀ x, sigma1Odd x = (gA * ArithmeticFunction.zeta) x := by
    intro x
    rw [ArithmeticFunction.mul_zeta_apply]
    simp only [sigma1Odd, hS, hgA]
  have s5 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 →
      sigma1Odd (m * n) = sigma1Odd m * sigma1Odd n := by
    intro m n _ _ hmn
    rw [hG, hG, hG]
    exact hGm.map_mul_of_coprime hmn
  refine ⟨hA, hOne', hC, hNm, hPos, hCancel, ⟨rfl, ?_, hUnits⟩, ⟨by decide, hEven⟩,
    ⟨by decide, h3iff, h3uniq⟩, s1, s2, s3, s4, s5⟩
  exact List.Nodup.of_map (fun q : Hurwitz => (q.x0, q.x1, q.x2, q.x3)) (by decide +kernel)
