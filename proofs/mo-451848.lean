import OMAStatements.S_mo_451848
import Mathlib

/-!
Parts 1 to 3: the raw operations form a commutative ring (`CommRing.ofMinimalAxioms`).
`wpPowE s` is closed under addition and under multiplication by any element; it lies in every
prime lying over `wp` (for `s ≥ 1`, an element `y = (∏ f) e` satisfies `y ^ 2 ∈ 𝒪_s · wp`).
Everything then follows from the decomposition `x = a + b`, `a ∈ R_F`, `b ∈ wpPowE s`.
Part 4: explicit witnesses; `(p^s, 0) ∉ p 𝒪_s` because `p d = p^s` and `p^s ∣ d` is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451848.main := by
  refine ⟨?_, ?_⟩
  · intro R zero one add mul neg hA1 hA2 hA3 hA4 hM1 hM2 hM3 hD sumR prodR RF wp hRF1 hRFadd
      hRFneg hRFmul hwpRF hwp0 hwpadd hwpneg hwpmul hwp1 hwpprime wpProd wpPowE Os qs s hs hRW
    let _ : CommRing R := @CommRing.ofMinimalAxioms R ⟨add⟩ ⟨mul⟩ ⟨neg⟩ ⟨zero⟩ ⟨one⟩
      hA1 hA3 hA4 hM1 hM2 hM3 hD
    have hA : ∀ a b : R, add a b = a + b := fun _ _ => rfl
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have hsum : ∀ n (t : ℕ → R), sumR n t = ∑ i ∈ Finset.range n, t i := by
      intro n t
      induction n with
      | zero => rw [Finset.sum_range_zero]; rfl
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
    have RF0 : RF 0 := by
      have h := hRFadd _ _ (hRFneg one hRF1) hRF1
      rw [hA4] at h
      exact h
    have W0 : wpPowE (k + 1) 0 := ⟨0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
    have Wadd : ∀ a b, wpPowE (k + 1) a → wpPowE (k + 1) b → wpPowE (k + 1) (a + b) := by
      rintro a b ⟨n, t, ht, rfl⟩ ⟨m, u, hu, rfl⟩
      refine ⟨n + m, fun i => if i < n then t i else u (i - n), fun i hi => ?_, ?_⟩
      · show wpProd (k + 1) (if i < n then t i else u (i - n))
        by_cases h : i < n
        · rw [if_pos h]
          exact ht i h
        · rw [if_neg h]
          exact hu _ (by omega)
      · rw [hsum, hsum, hsum, Finset.sum_range_add]
        congr 1
        · exact Finset.sum_congr rfl (fun i hi => (if_pos (Finset.mem_range.mp hi)).symm)
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          show u i = if n + i < n then t (n + i) else u (n + i - n)
          rw [if_neg (by omega), Nat.add_sub_cancel_left]
    have Wmul : ∀ r b, wpPowE (k + 1) b → wpPowE (k + 1) (r * b) := by
      rintro r b ⟨n, t, ht, rfl⟩
      refine ⟨n, fun i => r * t i, fun i hi => ?_, ?_⟩
      · obtain ⟨f, e, hf, he⟩ := ht i hi
        refine ⟨f, r * e, hf, ?_⟩
        show r * t i = prodR (k + 1) f * (r * e)
        rw [he]
        show r * (prodR (k + 1) f * e) = prodR (k + 1) f * (r * e)
        ring
      · show r * sumR n t = sumR n (fun i => r * t i)
        rw [hsum, hsum, Finset.mul_sum]
    have Wneg : ∀ b, wpPowE (k + 1) b → wpPowE (k + 1) (-b) := by
      intro b hb
      have h := Wmul (-1) b hb
      rw [neg_one_mul] at h
      exact h
    have Wgen : ∀ y, wpProd (k + 1) y → wpPowE (k + 1) y := fun y hy =>
      ⟨1, fun _ => y, fun _ _ => hy, by rw [hsum]; simp⟩
    have Wfac : ∀ y, wpProd (k + 1) y → ∃ g e, wp g ∧ y = g * e ∧ wpProd (k + 1) (e * y) := by
      rintro y ⟨f, e0, hf, rfl⟩
      refine ⟨f k, prodR k f * e0, hf k (by omega), ?_, f, prodR k f * e0 * e0, hf, ?_⟩
      · show prodR k f * f k * e0 = f k * (prodR k f * e0)
        ring
      · show prodR k f * e0 * (prodR k f * f k * e0) = prodR k f * f k * (prodR k f * e0 * e0)
        ring
    have RFOs : ∀ a, RF a → Os (k + 1) a := fun a ha => ⟨a, 0, ha, W0, (add_zero a).symm⟩
    have WOs : ∀ b, wpPowE (k + 1) b → Os (k + 1) b := fun b hb => ⟨0, b, RF0, hb, (zero_add b).symm⟩
    have qsOs : ∀ x, qs (k + 1) x → Os (k + 1) x := by
      rintro x ⟨c, w, hc, hw, rfl⟩
      exact ⟨c, w, hwpRF c hc, hw, rfl⟩
    have qsadd : ∀ x y, qs (k + 1) x → qs (k + 1) y → qs (k + 1) (x + y) := by
      rintro x y ⟨c, w, hc, hw, rfl⟩ ⟨c', w', hc', hw', rfl⟩
      refine ⟨c + c', w + w', hwpadd c c' hc hc', Wadd w w' hw hw', ?_⟩
      show c + w + (c' + w') = c + c' + (w + w')
      ring
    have qsneg : ∀ x, qs (k + 1) x → qs (k + 1) (-x) := by
      rintro x ⟨c, w, hc, hw, rfl⟩
      refine ⟨-c, -w, hwpneg c hc, Wneg w hw, ?_⟩
      show -(c + w) = -c + -w
      ring
    have qsmul : ∀ x y, Os (k + 1) x → qs (k + 1) y → qs (k + 1) (x * y) := by
      rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨c, w, hc, hw, rfl⟩
      refine ⟨a * c, a * w + c * b + b * w, hwpmul a c ha hc,
        Wadd _ _ (Wadd _ _ (Wmul a w hw) (Wmul c b hb)) (Wmul b w hw), ?_⟩
      show (a + b) * (c + w) = a * c + (a * w + c * b + b * w)
      ring
    have qsRF : ∀ a, RF a → (qs (k + 1) a ↔ wp a) := by
      intro a ha
      constructor
      · rintro ⟨c, w, hc, hw, he⟩
        have hwe : w = a + -c := by
          rw [he, hA]
          ring
        have hRFw : RF w := by
          rw [hwe]
          exact hRFadd _ _ ha (hRFneg _ (hwpRF c hc))
        rw [he]
        exact hwpadd c w hc (hRW w hRFw hw)
      · intro h
        exact ⟨a, 0, h, W0, (add_zero a).symm⟩
    have G : ∀ I : R → Prop, I 0 → (∀ x y, I x → I y → I (x + y)) → (∀ x, I x → I (-x)) →
        (∀ a, RF a → (I a ↔ wp a)) → (∀ y, wpProd (k + 1) y → I y) →
        ∀ x, Os (k + 1) x → (I x ↔ qs (k + 1) x) := by
      intro I hI0 hIadd hIneg hIwp hIgen
      have WI : ∀ b, wpPowE (k + 1) b → I b := by
        rintro b ⟨n, t, ht, rfl⟩
        rw [hsum]
        induction n with
        | zero =>
          rw [Finset.sum_range_zero]
          exact hI0
        | succ n ih =>
          rw [Finset.sum_range_succ]
          exact hIadd _ _ (ih (fun i hi => ht i (by omega))) (hIgen _ (ht n (by omega)))
      rintro x ⟨a, b, ha, hb, rfl⟩
      constructor
      · intro hx
        have h := hIadd _ _ hx (hIneg _ (WI b hb))
        rw [hA, add_neg_cancel_right] at h
        exact ⟨a, b, (hIwp a ha).mp h, hb, rfl⟩
      · rintro ⟨c, w, hc, hw, he⟩
        rw [he]
        exact hIadd c w ((hIwp c (hwpRF c hc)).mpr hc) (WI w hw)
    have PartP : ∀ P : R → Prop,
        (∀ x y, P x → P y → P (add x y)) →
        (∀ x, P x → P (neg x)) →
        (∀ x y, P y → P (mul x y)) →
        (∀ x y, P (mul x y) → P x ∨ P y) →
        (∀ a, RF a → (P a ↔ wp a)) →
        ∀ x, (P x ∧ Os (k + 1) x) ↔ qs (k + 1) x := by
      intro P hPadd hPneg hPmul _ hPwp x
      have hP0 : P 0 := (hPwp 0 RF0).mpr hwp0
      have hPgen : ∀ y, wpProd (k + 1) y → P y := by
        intro y hy
        obtain ⟨g, e, hg, rfl, _⟩ := Wfac y hy
        have h := hPmul e g ((hPwp g (hwpRF g hg)).mpr hg)
        have e2 : mul e g = g * e := hM2 e g
        rw [e2] at h
        exact h
      constructor
      · rintro ⟨hP, hOs⟩
        exact (G P hP0 hPadd hPneg hPwp hPgen x hOs).mp hP
      · intro hq
        exact ⟨(G P hP0 hPadd hPneg hPwp hPgen x (qsOs x hq)).mpr hq, qsOs x hq⟩
    refine ⟨⟨⟨⟨one, 0, hRF1, W0, (add_zero (1 : R)).symm⟩, ?_, ?_, ?_, RFOs, WOs⟩,
      ⟨qsOs, ⟨0, 0, hwp0, W0, (add_zero (0 : R)).symm⟩, qsadd, qsneg, qsmul, qsRF,
        fun h => hwp1 ((qsRF one hRF1).mp h), ?_⟩, ?_⟩, ⟨?_, PartP⟩, ?_⟩
    · rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
      refine ⟨a + a', b + b', hRFadd a a' ha ha', Wadd b b' hb hb', ?_⟩
      show a + b + (a' + b') = a + a' + (b + b')
      ring
    · rintro x ⟨a, b, ha, hb, rfl⟩
      refine ⟨-a, -b, hRFneg a ha, Wneg b hb, ?_⟩
      show -(a + b) = -a + -b
      ring
    · rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
      refine ⟨a * a', a * b' + a' * b + b * b', hRFmul a a' ha ha',
        Wadd _ _ (Wadd _ _ (Wmul a b' hb') (Wmul a' b hb)) (Wmul b b' hb'), ?_⟩
      show (a + b) * (a' + b') = a * a' + (a * b' + a' * b + b * b')
      ring
    · rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩ hxy
      have hw' : wpPowE (k + 1) (a * b' + a' * b + b * b') :=
        Wadd _ _ (Wadd _ _ (Wmul a b' hb') (Wmul a' b hb)) (Wmul b b' hb')
      have h1 := qsadd _ _ hxy (qsneg (a * b' + a' * b + b * b') ⟨0, _, hwp0, hw', (zero_add _).symm⟩)
      have e : mul (add a b) (add a' b') + -(a * b' + a' * b + b * b') = a * a' := by
        show (a + b) * (a' + b') + -(a * b' + a' * b + b * b') = a * a'
        ring
      rw [e] at h1
      have h2 := (qsRF _ (hRFmul a a' ha ha')).mp h1
      rcases hwpprime a a' ha ha' h2 with h | h
      · exact Or.inl ⟨a, b, h, hb, rfl⟩
      · exact Or.inr ⟨a', b', h, hb', rfl⟩
    · intro hmax
      rintro x ⟨a, b, ha, hb, rfl⟩ hnq
      have hna : ¬ wp a := fun h => hnq ⟨a, b, h, hb, rfl⟩
      obtain ⟨b', c, hb'RF, hc, he⟩ := hmax a ha hna
      have he' : a * b' + c = 1 := he
      refine ⟨b', c + -(b' * b), RFOs b' hb'RF, ⟨c, -(b' * b), hc, Wneg _ (Wmul b' b hb), rfl⟩, ?_⟩
      show (a + b) * b' + (c + -(b' * b)) = 1
      rw [← he']
      ring
    · intro Q hQOs hQadd hQneg hQmul hQprime hQwp x
      have hQ0 : Q 0 := (hQwp 0 RF0).mpr hwp0
      have hQgen : ∀ y, wpProd (k + 1) y → Q y := by
        intro y hy
        obtain ⟨g, e, hg, rfl, hey⟩ := Wfac y hy
        have hOsy : Os (k + 1) (g * e) := WOs _ (Wgen _ hy)
        have h := hQmul _ g (WOs _ (Wgen _ hey)) ((hQwp g (hwpRF g hg)).mpr hg)
        have e2 : mul (e * (g * e)) g = mul (g * e) (g * e) := by
          show e * (g * e) * g = g * e * (g * e)
          ring
        rw [e2] at h
        exact (hQprime _ _ hOsy hOsy h).elim id id
      constructor
      · intro hx
        exact (G Q hQ0 hQadd hQneg hQwp hQgen x (hQOs x hx)).mp hx
      · intro hq
        exact (G Q hQ0 hQadd hQneg hQwp hQgen x (qsOs x hq)).mpr hq
    · intro M mzero madd smul hm0 hsm0 hsmadd haddsm hmulsm tors
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m
        constructor
        · intro h
          exact ⟨fun r hr => h r ⟨r, 0, hr, W0, (add_zero r).symm⟩,
            fun r hr => h r ⟨0, r, hwp0, hr, (zero_add r).symm⟩⟩
        · rintro ⟨h1, h2⟩ r ⟨c, w, hc, hw, rfl⟩
          rw [haddsm c w m (RFOs c (hwpRF c hc)) (WOs w hw), h1 c hc, h2 w hw, hm0]
      · intro r hr
        exact hsm0 r (qsOs r hr)
      · intro m1 m2 h1 h2 r hr
        rw [hsmadd r m1 m2 (qsOs r hr), h1 r hr, h2 r hr, hm0]
      · intro r m hr hm q hq
        rw [← hmulsm q r m (qsOs q hq) hr]
        have h := qsmul r q hr hq
        have e : r * q = mul q r := hM2 r q
        rw [e] at h
        exact hm _ h
      · intro P1 P2 h1a h1n h1m h1p h1w h2a h2n h2m h2p h2w m
        have hP1 := PartP P1 h1a h1n h1m h1p h1w
        have hP2 := PartP P2 h2a h2n h2m h2p h2w
        constructor
        · intro h r hr
          exact h r ((hP1 r).mpr ((hP2 r).mp hr))
        · intro h r hr
          exact h r ((hP2 r).mpr ((hP1 r).mp hr))
  · intro p hp p1 p2 OsZ qsZ pOsZ
    have hp1 : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h
      have := hp.one_lt
      omega
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    refine ⟨⟨(0, 1), dvd_zero _, fun h => hp1 h⟩, ⟨(1, 0), fun r hr => ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show (p : ℤ) ∣ r.1 * 1
      rw [mul_one]
      exact hr
    · show (p : ℤ) ∣ r.2 * 0
      rw [mul_zero]
      exact dvd_zero _
    · intro h
      have := (h (1, 0) (dvd_zero _)).1
      exact hp1 (by simpa using this)
    · intro s hs
      have hpps : (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self _ (by omega)
      have hps : (0 : ℤ) < ((p ^ s : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos s
      have key : ∀ d : ℤ, (p : ℤ) * d = ((p ^ s : ℕ) : ℤ) → ¬ ((p ^ s : ℕ) : ℤ) ∣ d := by
        intro d hd hdiv
        have hdpos : 0 < d := by nlinarith
        rw [← hd] at hdiv
        have := Int.le_of_dvd hdpos hdiv
        nlinarith
      refine ⟨fun z => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        have h2' : ((p ^ s : ℕ) : ℤ) ∣ z.1 - z.2 := h2
        refine ⟨h2, h1, ?_⟩
        have := dvd_sub h1 (hpps.trans h2')
        simpa using this
      · rintro ⟨h1, h2, _⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        have h2' : ((p ^ s : ℕ) : ℤ) ∣ z.1 - z.2 := h2
        refine ⟨h2, ?_, h1⟩
        have := dvd_add h1 (hpps.trans h2')
        simpa using this
      · rintro ⟨h1, _, h3⟩
        exact ⟨h3, h1⟩
      · show ((p ^ s : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) - 0
        simp
      · rintro ⟨u, hu, he⟩
        have hu' : ((p ^ s : ℕ) : ℤ) ∣ u.1 - u.2 := hu
        simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        exact key (u.1 - u.2) (by linarith) hu'
      · rintro r ⟨_, ⟨a, ha⟩, _⟩
        refine ⟨(a * ((p ^ s : ℕ) : ℤ), 0), ?_, ?_⟩
        · show ((p ^ s : ℕ) : ℤ) ∣ a * ((p ^ s : ℕ) : ℤ) - 0
          rw [sub_zero]
          exact dvd_mul_left _ _
        refine Prod.ext ?_ ?_
        · show r.1 * ((p ^ s : ℕ) : ℤ) = (p : ℤ) * (a * ((p ^ s : ℕ) : ℤ))
          rw [ha]
          ring
        · show r.2 * 0 = (p : ℤ) * 0
          ring
      · show ((p ^ s : ℕ) : ℤ) ∣ (1 : ℤ) - 1
        simp
      · intro h
        obtain ⟨u, hu, he⟩ := h (((p ^ s : ℕ) : ℤ) + p, p)
          ⟨by show ((p ^ s : ℕ) : ℤ) ∣ ((p ^ s : ℕ) : ℤ) + p - p; simp,
            by show (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) + p; exact dvd_add hpps (dvd_refl _),
            by show (p : ℤ) ∣ (p : ℤ); exact dvd_refl _⟩
        have hu' : ((p ^ s : ℕ) : ℤ) ∣ u.1 - u.2 := hu
        simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        exact key (u.1 - u.2) (by linarith) hu'
