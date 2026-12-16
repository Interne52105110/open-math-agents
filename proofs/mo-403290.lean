import OMAStatements.S_mo_403290
import Mathlib

/-!
Count the kernel by enumerating multiples of the additive order.
Invert the partition by minimal period, then group points by periodic orbit.
The specializations reduce to divisibility of geometric sums.
-/

open OMA.S_mo_403290 Function Finset ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  classical
  have fixed (M : ℕ) [NeZero M] (a : ℤ) (k : ℕ) :
      (coxeterFixedSet M a k).card = Nat.gcd (a ^ k - 1).natAbs M := by
    let b := a ^ k - 1
    let g := Nat.gcd b.natAbs M
    let t := M / g
    have hm := NeZero.pos M
    have hg : g ∣ M := Nat.gcd_dvd_right _ _
    have ht : t * g = M := Nat.div_mul_cancel hg
    have tp : 0 < t := Nat.pos_of_mul_pos_right (ht.symm ▸ hm : 0 < t * g)
    have mem (x : ZMod M) : x ∈ coxeterFixedSet M a k ↔ t ∣ x.val := by
      have ho : addOrderOf (b : ZMod M) = t := by
        have h := ZMod.addOrderOf_coe b.natAbs (NeZero.ne M)
        rw [Nat.gcd_comm] at h
        rcases le_total 0 b with hb | hb
        · rwa [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hb] at h
        · rwa [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hb, Int.cast_neg,
            addOrderOf_neg] at h
      rw [← ho, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_zmod_val,
        mul_comm]
      simp [coxeterFixedSet, b]
    have val (i : ℕ) (hi : i ∈ range g) : ((↑(t * i) : ZMod M)).val = t * i :=
      ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) tp).trans_eq ht)
    change _ = g
    conv_rhs => rw [← card_range g]
    symm
    apply card_bij (fun i _ => (↑(t * i) : ZMod M))
    · intro i hi
      rw [mem, val i hi]
      exact dvd_mul_right _ _
    · intro i hi j hj e
      exact Nat.eq_of_mul_eq_mul_left tp ((val i hi).symm.trans
        ((congrArg ZMod.val e).trans (val j hj)))
    · intro x hx
      obtain ⟨i, hi⟩ := (mem x).mp hx
      refine ⟨i, mem_range.mpr ?_, by rw [← hi, ZMod.natCast_zmod_val]⟩
      exact lt_of_mul_lt_mul_left' (hi.symm.trans_lt ((x.val_lt).trans_eq ht.symm))
  have general (M : ℕ) [NeZero M] (a : ℤ) (h : ℕ) (hh : 1 ≤ h)
      (ha : (a : ZMod M) ^ h = 1) :
      ((coxeterRegularSet M a h).card : ℤ) =
        ∑ d ∈ h.divisors, moebius d * (Nat.gcd (a ^ (h / d) - 1).natAbs M : ℤ) ∧
      h ∣ (coxeterRegularSet M a h).card := by
    let f : ZMod M → ZMod M := fun x => a * x
    have per (x : ZMod M) (k : ℕ) :
        IsPeriodicPt f k x ↔ ((a : ZMod M) ^ k - 1) * x = 0 := by
      change f^[k] x = x ↔ _
      rw [sub_mul, one_mul, sub_eq_zero]
      have e : f^[k] x = (a : ZMod M) ^ k * x := by
        induction k with
        | zero => simp
        | succ k ih => rw [iterate_succ_apply', ih, pow_succ', mul_assoc]
      rw [e]
    have ph (x : ZMod M) : IsPeriodicPt f h x := (per x h).mpr (by rw [ha]; simp)
    have pp (x : ZMod M) : x ∈ periodicPts f := ⟨h, hh, ph x⟩
    let S := fun k => univ.filter (fun x => minimalPeriod f x = k)
    have reg : coxeterRegularSet M a h = S h := by
      ext x
      simp only [coxeterRegularSet, S, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · intro H
        exact le_antisymm ((ph x).minimalPeriod_le hh) (le_of_not_gt fun lt =>
          H _ lt ((ph x).minimalPeriod_pos hh) ((per x _).mp (isPeriodicPt_minimalPeriod f x)))
      · intro e k hk hp he
        exact hk.not_ge (e ▸ ((per x k).mpr he).minimalPeriod_le hp : h ≤ k)
    rw [reg]
    constructor
    · let G := fun k : ℕ => (Nat.gcd (a ^ k - 1).natAbs M : ℤ)
      have H : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, ((S i).card : ℤ) = G n := by
        intro n hn
        unfold G S
        rw [← fixed M a n, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
        congr 2
        ext x
        simp [coxeterFixedSet, Nat.mem_divisors, hn.ne', ← isPeriodicPt_iff_minimalPeriod_dvd, per]
      have E := sum_eq_iff_sum_mul_moebius_eq.mp H h hh
      simp only [Int.cast_id] at E
      rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℤ) * G j)] at E
      exact E.symm
    · rw [card_eq_sum_card_image (periodicOrbit f)]
      apply dvd_sum
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      have ex := (mem_filter.mp hx).2
      have E : ((S h).filter fun y => periodicOrbit f y = periodicOrbit f x) =
          (range (minimalPeriod f x)).image (fun i => f^[i] x) := by
        ext y
        constructor
        · intro hy
          have hy' := self_mem_periodicOrbit (pp y)
          rw [(mem_filter.mp hy).2, periodicOrbit_def, Cycle.mem_coe_iff, List.mem_map] at hy'
          simpa only [mem_image, mem_range, List.mem_range] using hy'
        · intro hy
          obtain ⟨i, _, rfl⟩ := mem_image.mp hy
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (minimalPeriod_apply_iterate
            (pp x) i).trans ex⟩, periodicOrbit_apply_iterate_eq (pp x) i⟩
      rw [E, card_image_of_injOn, card_range, ex]
      · intro i hi j hj
        exact iterate_injOn_Iio_minimalPeriod (f := f) (x := x) (mem_range.mp hi) (mem_range.mp hj)
  refine ⟨fun M _ a h hh ha => ⟨fixed M a, general M a h hh ha⟩, ?_⟩
  have pos (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : 1 ≤ q ^ k :=
    Nat.one_le_pow k q (by omega)
  have diff (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
      ((q : ℤ) ^ k - 1).natAbs = q ^ k - 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub (pos q hq k),
      Int.natAbs_natCast]
  have congr1 (q : ℕ) (hq : 2 ≤ q) (k M : ℕ) (hd : M ∣ q ^ k - 1) :
      (↑(q : ℤ) : ZMod M) ^ k = 1 := by
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (pos q hq k), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at H
    rw [Int.cast_natCast, H]
  have vanish (n : ℕ) (hn : 2 ≤ n) : ∑ d ∈ n.divisors, moebius d = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
  have fac (q : ℕ) (hq : 2 ≤ q) (k n : ℕ) (hk : k ∣ n) :
      Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
        ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
    let B := (q ^ k - 1) / (q - 1)
    let T := ∑ i ∈ range (n / k), (q ^ k) ^ i
    have H : B * (q - 1) = q ^ k - 1 := by
      apply Nat.div_mul_cancel
      exact ⟨∑ i ∈ range k, q ^ i, ((mul_comm _ _).trans (geom_sum_mul_of_one_le (show 1 ≤ q by omega) k)).symm⟩
    have J : (q ^ n - 1) / (q - 1) = B * T := by
      have e : B * T * (q - 1) = q ^ n - 1 := by
        rw [mul_comm B, mul_assoc, H, geom_sum_mul_of_one_le (pos q hq k), ← pow_mul,
          Nat.mul_div_cancel' hk]
      rw [← e, Nat.mul_div_cancel _ (show 0 < q - 1 by omega)]
    have ht : T ≡ n / k [MOD q - 1] := by
      have hq' : (q : ZMod (q - 1)) = 1 := by
        simpa using congr1 q hq 1 (q - 1) (by simp)
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [T, hq']
    change _ = B * _
    rw [J, ← H, Nat.gcd_mul_left, Nat.gcd_comm (q - 1) T, ht.gcd_eq, Nat.gcd_comm]
  have pgl (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q ^ n - 1) / (q - 1))] :
      ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
        ∑ d ∈ n.divisors, moebius d *
          (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ) := by
    have hd : (q ^ n - 1) / (q - 1) ∣ q ^ n - 1 := by
      apply Nat.div_dvd_of_dvd
      exact ⟨∑ i ∈ range n, q ^ i, ((mul_comm _ _).trans (geom_sum_mul_of_one_le (show 1 ≤ q by omega) n)).symm⟩
    rw [(general _ _ _ hn (congr1 q hq n _ hd)).1]
    apply sum_congr rfl
    intro d h
    have e := (Nat.mem_divisors.mp h).1
    rw [diff q hq, fac q hq _ n (Nat.div_dvd_of_dvd e), Nat.div_div_self e (by omega)]
  refine ⟨?_, fun q n hq hn => ⟨fun k hk => fac q hq k n hk, pgl q n hq hn⟩, ?_, ?_, ?_⟩
  · intro q n hq hn inst
    rw [(general _ _ _ (show 1 ≤ n by omega) (congr1 q hq n _ (dvd_refl _))).1]
    have E : ∀ d ∈ n.divisors, moebius d *
        (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ) =
        moebius d * (q : ℤ) ^ (n / d) - moebius d := by
      intro d hd
      rw [diff q hq, Nat.pow_sub_one_gcd_pow_sub_one,
        Nat.gcd_eq_left (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1),
        Nat.cast_sub (pos q hq _), Nat.cast_one, Nat.cast_pow, mul_sub, mul_one]
    rw [sum_congr rfl E, sum_sub_distrib, vanish n hn, sub_zero]
    rfl
  · intro q hq inst
    have H := pgl q 2 hq (by decide)
    have E : (q ^ 2 - 1) / (q - 1) = q + 1 := by
      rw [← geom_sum_mul_of_one_le (show 1 ≤ q by omega) 2,
        Nat.mul_div_cancel _ (show 0 < q - 1 by omega)]
      simp [sum_range_succ, add_comm]
    rw [Nat.prime_two.divisors, sum_pair (by decide : (1 : ℕ) ≠ 2),
      moebius_apply_prime Nat.prime_two] at H
    simp only [Nat.div_one, Nat.gcd_one_right, mul_one, E, Nat.div_self (by decide : 0 < 2),
      pow_one, Nat.div_self (show 0 < q - 1 by omega), one_mul] at H
    have D : Nat.gcd (q - 1) 2 = if q % 2 = 0 then 1 else 2 := by
      rw [Nat.gcd_comm, Nat.gcd_rec 2]
      split
      · rw [show (q - 1) % 2 = 1 by omega]; decide
      · rw [show (q - 1) % 2 = 0 by omega]; decide
    rw [D] at H
    simp at H
    split_ifs at * <;> omega
  · intro q n hq hn ho inst
    have odd : Odd n := Nat.odd_iff.mpr ho
    have neg (k : ℕ) (hk : Odd k) : ((-(q : ℤ)) ^ k - 1).natAbs = q ^ k + 1 := by
      rw [hk.neg_pow, ← neg_add', Int.natAbs_neg, ← Nat.cast_pow, ← Nat.cast_one (R := ℤ),
        ← Nat.cast_add, Int.natAbs_natCast]
    have he : (↑(-(q : ℤ)) : ZMod (q ^ n + 1)) ^ n = 1 := by
      rw [Int.cast_neg, Int.cast_natCast, odd.neg_pow]
      have h := ZMod.natCast_self (q ^ n + 1)
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
      exact neg_eq_iff_add_eq_zero.mpr h
    rw [(general _ _ _ (by omega) he).1]
    have E : ∀ d ∈ n.divisors, moebius d *
        (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
        moebius d * (q : ℤ) ^ (n / d) + moebius d := by
      intro d hd
      have dk := (Nat.mem_divisors.mp hd).1
      have ok : Odd (n / d) := odd.of_dvd_nat (Nat.div_dvd_of_dvd dk)
      have hdv : q ^ (n / d) + 1 ∣ q ^ n + 1 := by
        have h := (odd.of_dvd_nat dk).nat_add_dvd_pow_add_pow (q ^ (n / d)) 1
        rwa [one_pow, ← pow_mul, Nat.div_mul_cancel dk] at h
      rw [neg _ ok, Nat.gcd_eq_left hdv, Nat.cast_add, Nat.cast_one, Nat.cast_pow, mul_add, mul_one]
    rw [sum_congr rfl E, sum_add_distrib, vanish n (by omega), add_zero]
    rfl
  · intro q n hq hn
    have square (l : ℕ) : q ^ l + 1 ∣ q ^ (2 * l) - 1 := by
      rw [pow_mul']
      exact ⟨q ^ l - 1, by rw [sq, Nat.mul_sub, add_mul, one_mul, mul_one]; omega⟩
    have oddDiv (d : ℕ) (hd : d ∣ 2 * n) (ho : d % 2 = 1) : d ∣ n := by
      exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).dvd_of_dvd_mul_left hd
    have gc (k : ℕ) (hk : k ∣ 2 * n) :
        Nat.gcd (q ^ k - 1) (q ^ n + 1) =
          if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
      have kp := Nat.pos_of_dvd_of_pos hk (by omega)
      split
      · rename_i h
        have E : q ^ n + 1 ≡ 2 [MOD q ^ k - 1] := by
          have e := (Nat.modEq_iff_dvd' (pos q hq n)).mpr (Nat.pow_sub_one_dvd_pow_sub_one q h)
          exact e.symm.add_right 1
        have F : q ^ k ≡ q [MOD 2] := by
          rw [Nat.ModEq, Nat.pow_mod]
          rcases Nat.mod_two_eq_zero_or_one q with e | e
          · rw [e, zero_pow kp.ne']; decide
          · rw [e, one_pow]; decide
        rw [Nat.gcd_comm, E.gcd_eq, Nat.gcd_comm,
          (F.sub_right (pos q hq k) (show 1 ≤ q by omega)).gcd_eq]
      · rename_i h
        obtain ⟨d, hd⟩ := hk
        have od : Odd d := by
          rw [Nat.odd_iff]
          by_contra he
          apply h
          refine ⟨d / 2, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
          rw [hd, mul_left_comm 2 k, show 2 * (d / 2) = d by omega]
        have ek : 2 ∣ k := by
          exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ k * d by rw [← hd]; simp)).resolve_right
            od.not_two_dvd_nat
        have ek' := Nat.mul_div_cancel' ek
        have en : n = k / 2 * d := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          rw [hd, ← mul_assoc, ek']
        have low : q ^ (k / 2) + 1 ∣ q ^ n + 1 := by
          rw [en, pow_mul]
          simpa using od.nat_add_dvd_pow_add_pow (q ^ (k / 2)) 1
        apply Nat.dvd_antisymm
        · let g := Nat.gcd (q ^ k - 1) (q ^ n + 1)
          have E : (q : ZMod g) ^ k = 1 := by
            simpa using congr1 q hq k g (Nat.gcd_dvd_left _ _)
          have F := (ZMod.natCast_eq_zero_iff (q ^ n + 1) g).mpr (Nat.gcd_dvd_right _ _)
          obtain ⟨j, hj⟩ := od
          have e : n = k * j + k / 2 := by
            rw [en, hj, mul_add, mul_one, ← mul_assoc, Nat.div_mul_cancel ek]
          rw [Nat.cast_add, Nat.cast_pow, e, pow_add, pow_mul, E, one_pow, one_mul] at F
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow]
          exact F
        · exact Nat.dvd_gcd (by simpa only [ek'] using square (k / 2)) low
    refine ⟨gc, ?_⟩
    intro inst
    rw [(general _ _ _ (by omega) (congr1 q hq _ _ (square n))).1]
    let F := fun d : ℕ => moebius d *
      (Nat.gcd ((q : ℤ) ^ (2 * n / d) - 1).natAbs (q ^ n + 1) : ℤ)
    change ∑ d ∈ (2 * n).divisors, F d = _
    rw [← sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1), mul_sum]
    congr 1
    · have eq : ((2 * n).divisors.filter fun d => d % 2 = 1) =
          n.divisors.filter fun d => d % 2 = 1 := by
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨⟨oddDiv d h.1.1 h.2, by omega⟩, h.2⟩,
          fun h => ⟨⟨dvd_mul_of_dvd_right h.1.1 _, by omega⟩, h.2⟩⟩
      rw [eq]
      apply sum_congr rfl
      intro d hd
      obtain ⟨hd, ho⟩ := mem_filter.mp hd
      have dn := (Nat.mem_divisors.mp hd).1
      have e : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc _ dn
      have nd : ¬ 2 * (n / d) ∣ n := by
        rintro ⟨j, hj⟩
        have H : d = 2 * j := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hn dn)
            (Nat.pos_of_dvd_of_pos dn hn) : 0 < n / d)
          rw [Nat.div_mul_cancel dn, ← mul_assoc, mul_comm (n / d) 2]
          exact hj
        omega
      unfold F
      rw [diff q hq, gc _ (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right dn 2)), e, if_neg nd,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · symm
      apply sum_bij (fun i _ => 2 * i)
      · intro i hi
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2
          (Nat.mem_divisors.mp hi).1, by omega⟩, by omega⟩
      · intro i _ j _ e
        omega
      · intro d hd
        obtain ⟨hd, ho⟩ := mem_filter.mp hd
        have e : d = 2 * (d / 2) := by omega
        have h := (Nat.mem_divisors.mp hd).1
        rw [e] at h
        exact ⟨d / 2, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h,
          by omega⟩, e.symm⟩
      · intro i hi
        have h := (Nat.mem_divisors.mp hi).1
        unfold F
        rw [diff q hq, Nat.mul_div_mul_left _ _ (by decide : 0 < 2),
          gc _ (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd h) 2),
          if_pos (Nat.div_dvd_of_dvd h), mul_comm]
