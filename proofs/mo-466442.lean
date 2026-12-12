import OMAStatements.S_mo_466442
import Mathlib

/-!
Part 1: `pi = u * t ^ m` forces `pi ∣ t`, then `pi ∣ 1` after cancelling `pi`.
Part 2 is `dvd_sub_pow_of_dvd_sub`.
Part 3: `x ^ q - c ^ q = (geometric sum) * (x - c)` and the geometric sum lies in `m` (it is
`q * c ^ (q - 1)` modulo `m`); induction on `f`. Evaluation at `(a, b)` sends `m ^ 2` into `(q ^ 2)`.
Part 4: explicit evaluations and divisibility arguments, using `exists_add_pow_prime_eq`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466442.main := by
  have powlem : ∀ (S : Type) [CommRing S] (I : Ideal S) (q : ℕ) (x y : S),
      x - y ∈ I → (q : S) ∈ I → x ^ q - y ^ q ∈ I ^ 2 := by
    intro S _ I q x y hxy hq
    have hmk : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := Ideal.Quotient.eq.mpr hxy
    have hs : (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      simp only [map_mul, map_pow, hmk]
      rw [geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk I),
        Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_mul]
    rw [← geom_sum₂_mul, pow_two]
    exact Ideal.mul_mem_mul hs hxy
  have P2 : ∀ (R : Type) [CommRing R] (q : Nat) (a a' : R),
      (q : R) ∣ (a - a') → (q : R) ^ 2 ∣ (a ^ q - a' ^ q) := by
    intro R _ q a a' h
    have := dvd_sub_pow_of_dvd_sub h 1
    simpa only [pow_one, Nat.reduceAdd] using this
  have P3 : ∀ (R : Type) [CommRing R] (q : Nat) (a b : R) (f : MvPolynomial (Fin 2) R),
      (OMA.S_mo_466442.frobPullback q f - MvPolynomial.C
          (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q f)) ∈
          (OMA.S_mo_466442.pointIdeal2 q a b) ^ 2) ∧
      (OMA.S_mo_466442.frobPullback q f ∈ (OMA.S_mo_466442.pointIdeal2 q a b) ^ 2 ↔
          (q : R) ^ 2 ∣ OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q f)) := by
    intro R _ q a b f
    have hXa : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) R) ∈
        OMA.S_mo_466442.pointIdeal2 q a b :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hXb : (MvPolynomial.X 1 - MvPolynomial.C b : MvPolynomial (Fin 2) R) ∈
        OMA.S_mo_466442.pointIdeal2 q a b :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hCq : (MvPolynomial.C (q : R) : MvPolynomial (Fin 2) R) ∈
        OMA.S_mo_466442.pointIdeal2 q a b :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hqm : ((q : MvPolynomial (Fin 2) R)) ∈ OMA.S_mo_466442.pointIdeal2 q a b := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := R)) q]
      exact hCq
    have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) R) -
        MvPolynomial.C (if i = 0 then a else b) ∈ OMA.S_mo_466442.pointIdeal2 q a b := by
      intro i
      fin_cases i
      · simpa using hXa
      · simpa using hXb
    have key : ∀ g : MvPolynomial (Fin 2) R,
        OMA.S_mo_466442.frobPullback q g - MvPolynomial.C
          (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q g)) ∈
          (OMA.S_mo_466442.pointIdeal2 q a b) ^ 2 := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp [OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.eval2]
      | add p r hp hr =>
        have e : OMA.S_mo_466442.frobPullback q (p + r) - MvPolynomial.C
            (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q (p + r))) =
            (OMA.S_mo_466442.frobPullback q p - MvPolynomial.C
              (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q p))) +
            (OMA.S_mo_466442.frobPullback q r - MvPolynomial.C
              (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q r))) := by
          simp only [OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.eval2,
            MvPolynomial.eval₂_add, map_add]
          ring
        rw [e]
        exact Ideal.add_mem _ hp hr
      | mul_X p i hp =>
        have e : OMA.S_mo_466442.frobPullback q (p * MvPolynomial.X i) - MvPolynomial.C
            (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q (p * MvPolynomial.X i))) =
            (OMA.S_mo_466442.frobPullback q p - MvPolynomial.C
              (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q p))) *
                MvPolynomial.X i ^ q +
            MvPolynomial.C (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q p)) *
              (MvPolynomial.X i ^ q - MvPolynomial.C (if i = 0 then a else b) ^ q) := by
          simp only [OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.eval2,
            MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_pow, MvPolynomial.eval_X]
          ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
          (Ideal.mul_mem_left _ _ (powlem _ _ q _ _ (hX i) hqm))
    have hm1 : OMA.S_mo_466442.pointIdeal2 q a b ≤ Ideal.comap
        (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b)) (Ideal.span {(q : R)}) := by
      rw [OMA.S_mo_466442.pointIdeal2, Ideal.span_le]
      rintro x hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp
      · rw [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.eval_C]
        exact Ideal.mem_span_singleton_self _
    have hm2 : OMA.S_mo_466442.pointIdeal2 q a b ^ 2 ≤ Ideal.comap
        (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b))
          (Ideal.span {(q : R) ^ 2}) := by
      rw [pow_two, Ideal.mul_le]
      intro x hx y hy
      have h1 := hm1 hx
      have h2 := hm1 hy
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h1 h2 ⊢
      rw [map_mul, pow_two]
      exact mul_dvd_mul h1 h2
    refine ⟨key f, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := Ideal.sub_mem _ h (key f)
      rw [sub_sub_cancel] at h1
      have h2 := hm2 h1
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, MvPolynomial.eval_C] at h2
      exact h2
    · obtain ⟨r, hr⟩ := h
      have h1 : MvPolynomial.C (OMA.S_mo_466442.eval2 a b (OMA.S_mo_466442.frobPullback q f)) ∈
          OMA.S_mo_466442.pointIdeal2 q a b ^ 2 := by
        rw [hr, map_mul, map_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hCq 2)
      have h2 := Ideal.add_mem _ (key f) h1
      rwa [sub_add_cancel] at h2
  refine ⟨?_, fun R _ q a a' _ h => P2 R q a a' h, ?_, ?_, ?_⟩
  · intro R _ _ pi u t m hp hu hm h
    have h1 : pi ∣ u * t ^ m := ⟨1, by rw [mul_one, h]⟩
    rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact hp.not_isUnit (isUnit_of_dvd_unit h2 hu)
    · obtain ⟨s, hs⟩ := hp.dvd_of_dvd_pow h2
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have h4 : pi * 1 = pi * (u * pi ^ (k + 1) * s ^ (k + 2)) := by
        rw [mul_one]
        nth_rewrite 1 [h]
        rw [hs]
        ring
      have h5 := mul_left_cancel₀ hp.ne_zero h4
      exact hp.not_isUnit (isUnit_of_dvd_one ⟨u * pi ^ k * s ^ (k + 2), by rw [h5]; ring⟩)
  · intro R _ q a b f _
    obtain ⟨h1, h2⟩ := P3 R q a b f
    exact ⟨h1, h2, fun h0 => h2.mpr (by rw [h0]; exact dvd_zero _)⟩
  · intro R _ _ q hq3 hqp hQ
    have hq : Nat.Prime q := Nat.prime_iff.mpr hqp
    have hE0 : ∀ a b : R, OMA.S_mo_466442.eval2 a b
        (OMA.S_mo_466442.frobPullback q (OMA.S_mo_466442.lineZero q)) =
        b ^ q - (1 + (q : R)) * a ^ q := by
      intro a b
      simp [OMA.S_mo_466442.eval2, OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.lineZero]
    have hE1 : ∀ a b : R, OMA.S_mo_466442.eval2 a b
        (OMA.S_mo_466442.frobPullback q (OMA.S_mo_466442.lineNoLift q)) =
        b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
      intro a b
      simp [OMA.S_mo_466442.eval2, OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.lineNoLift]
    have hER : ∀ a b : R, OMA.S_mo_466442.eval2 a b
        (OMA.S_mo_466442.frobPullback q (OMA.S_mo_466442.lineReg q)) =
        b ^ q - a ^ q - (q : R) := by
      intro a b
      simp [OMA.S_mo_466442.eval2, OMA.S_mo_466442.frobPullback, OMA.S_mo_466442.lineReg]
    have hQ0 : (q : R) ≠ 0 := hQ.ne_zero
    have hq0 : q ≠ 0 := by omega
    -- core criterion
    have crit : ∀ a b : R, (q : R) ∣ (b - a) →
        ((q : R) ^ 2 ∣ b ^ q - (1 + (q : R)) * a ^ q ↔ (q : R) ∣ a ∧ (q : R) ∣ b) := by
      intro a b hab
      have K := P2 R q b a hab
      have e : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
      rw [e]
      constructor
      · intro h
        have h1 : (q : R) ^ 2 ∣ (q : R) * a ^ q := by
          have := dvd_sub K h
          rwa [sub_sub_cancel] at this
        rw [pow_two] at h1
        have h2 : (q : R) ∣ a ^ q := (mul_dvd_mul_iff_left hQ0).mp h1
        have ha : (q : R) ∣ a := hQ.dvd_of_dvd_pow h2
        refine ⟨ha, ?_⟩
        have := dvd_add hab ha
        rwa [sub_add_cancel] at this
      · rintro ⟨ha, _⟩
        refine dvd_sub K ?_
        rw [pow_two]
        exact mul_dvd_mul_left _ (dvd_pow ha hq0)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [(P3 R q a b _).2, hE0]
      exact crit a b hab
    · rw [hE0, zero_pow hq0]
      ring
    · intro a b hab
      rw [(P3 R q a b _).2, hE1, ← crit a b hab]
      constructor
      · intro h
        have := dvd_add h (dvd_refl ((q : R) ^ 2))
        rwa [sub_add_cancel] at this
      · intro h
        exact dvd_sub h (dvd_refl _)
    · intro a b h
      rw [hE1] at h
      have hb : b ^ q = (1 + (q : R)) * a ^ q + (q : R) ^ 2 := by
        linear_combination h
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq (b - a) a
      rw [sub_add_cancel] at hr
      have hba : (q : R) ∣ b - a := by
        have h1 : (q : R) ∣ (b - a) ^ q := ⟨a ^ q + (q : R) - (b - a) * a * r, by
          linear_combination hb - hr⟩
        exact hQ.dvd_of_dvd_pow h1
      have hcrit : (q : R) ^ 2 ∣ b ^ q - (1 + (q : R)) * a ^ q := ⟨1, by
        linear_combination hb⟩
      obtain ⟨ha, hb'⟩ := (crit a b hba).mp hcrit
      have h3 : (q : R) ^ 3 ∣ (q : R) ^ q := pow_dvd_pow _ hq3
      have hA : (q : R) ^ 3 ∣ a ^ q := h3.trans (pow_dvd_pow_of_dvd ha q)
      have hB : (q : R) ^ 3 ∣ b ^ q := h3.trans (pow_dvd_pow_of_dvd hb' q)
      have h4 : (q : R) ^ 3 ∣ (q : R) ^ 2 := by
        have := dvd_sub hB (dvd_mul_of_dvd_right hA (1 + (q : R)))
        rwa [hb, add_sub_cancel_left] at this
      have h5 : (q : R) ^ 2 * (q : R) ∣ (q : R) ^ 2 * 1 := by
        rw [mul_one, ← pow_succ]
        exact h4
      exact hQ.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero 2 hQ0)).mp h5))
    · intro a b hab h
      rw [(P3 R q a b _).2, hER] at h
      have K := P2 R q b a hab
      have h1 : (q : R) ^ 2 ∣ (q : R) := by
        have := dvd_sub K h
        rwa [sub_sub_cancel] at this
      have h5 : (q : R) * (q : R) ∣ (q : R) * 1 := by
        rw [mul_one, ← pow_two]
        exact h1
      exact hQ.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hQ0).mp h5))
  · exact ⟨Nat.prime_three.prime, Int.prime_three⟩
