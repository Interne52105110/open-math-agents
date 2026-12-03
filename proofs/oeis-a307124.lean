import OMAStatements.S_oeis_a307124
import Mathlib

/-!
Chinese remainder counting. Modulo a prime q the good residue pairs (c, d) are those with
d not congruent to c and c + d not divisible by q: there are 2 of them for q = 2 and (q - 1)^2
for odd q. By the Chinese remainder theorem the count of good pairs below the primorial is
multiplicative, and the map c to c mod P sends Icc 1 P bijectively onto range P.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a307124.main := by
  classical
  intro n hn
  have hpp : ∀ j, (Nat.nth Nat.Prime j).Prime := fun j => Nat.prime_nth_prime j
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hPpos : ∀ k, 0 < OMA.S_oeis_a307124.primorialFirst k :=
    fun k => Finset.prod_pos fun j _ => (hpp j).pos
  have hPsucc : ∀ k, OMA.S_oeis_a307124.primorialFirst (k + 1) =
      OMA.S_oeis_a307124.primorialFirst k * Nat.nth Nat.Prime k :=
    fun k => Finset.prod_range_succ _ _
  have hPdvd : ∀ j k, j < k → Nat.nth Nat.Prime j ∣ OMA.S_oeis_a307124.primorialFirst k :=
    fun j k h => Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)
  have hcop : ∀ k, Nat.Coprime (OMA.S_oeis_a307124.primorialFirst k) (Nat.nth Nat.Prime k) :=
    fun k => Nat.Coprime.prod_left fun j hj =>
      (Nat.coprime_primes (hpp j) (hpp k)).2 (hmono.injective.ne (Finset.mem_range.1 hj).ne)
  have hmodinv : ∀ q M c d : ℕ, q ∣ M →
      ((d % M % q ≠ c % M % q ∧ (c % M + d % M) % q ≠ 0) ↔
        (d % q ≠ c % q ∧ (c + d) % q ≠ 0)) := by
    intro q M c d h
    have e : (c % M + d % M) % q = (c + d) % q := by
      rw [Nat.add_mod (c % M) (d % M) q, Nat.mod_mod_of_dvd _ h, Nat.mod_mod_of_dvd _ h,
        ← Nat.add_mod]
    rw [e, Nat.mod_mod_of_dvd _ h, Nat.mod_mod_of_dvd _ h]
  have crt : ∀ (M q : ℕ) (A B : ℕ → ℕ → Prop) (S T U : Finset (ℕ × ℕ)), 0 < M → 0 < q →
      Nat.Coprime M q → (∀ c d, A (c % M) (d % M) ↔ A c d) →
      (∀ c d, B (c % q) (d % q) ↔ B c d) →
      (∀ x : ℕ × ℕ, x ∈ S ↔ (x.1 < M * q ∧ x.2 < M * q) ∧ A x.1 x.2 ∧ B x.1 x.2) →
      (∀ x : ℕ × ℕ, x ∈ T ↔ (x.1 < M ∧ x.2 < M) ∧ A x.1 x.2) →
      (∀ x : ℕ × ℕ, x ∈ U ↔ (x.1 < q ∧ x.2 < q) ∧ B x.1 x.2) →
      S.card = T.card * U.card := by
    intro M q A B S T U hM hq co hA hB hS hT hU
    have hcr : ∀ x u, x < M → u < q → (Nat.chineseRemainder co x u : ℕ) % M = x ∧
        (Nat.chineseRemainder co x u : ℕ) % q = u ∧
        (Nat.chineseRemainder co x u : ℕ) < M * q := by
      intro x u hx hu
      have h1 : (Nat.chineseRemainder co x u : ℕ) % M = x % M := (Nat.chineseRemainder co x u).2.1
      have h2 : (Nat.chineseRemainder co x u : ℕ) % q = u % q := (Nat.chineseRemainder co x u).2.2
      exact ⟨h1.trans (Nat.mod_eq_of_lt hx), h2.trans (Nat.mod_eq_of_lt hu),
        Nat.chineseRemainder_lt_mul co x u hM.ne' hq.ne'⟩
    have huniq : ∀ c, c < M * q → (Nat.chineseRemainder co (c % M) (c % q) : ℕ) = c := by
      intro c hc
      have h := (Nat.chineseRemainder co (c % M) (c % q)).2
      have h3 : (Nat.chineseRemainder co (c % M) (c % q) : ℕ) ≡ c [MOD M * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul co).1
          ⟨h.1.trans (Nat.mod_modEq c M), h.2.trans (Nat.mod_modEq c q)⟩
      have h5 : (Nat.chineseRemainder co (c % M) (c % q) : ℕ) % (M * q) = c % (M * q) := h3
      rwa [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul co _ _ hM.ne' hq.ne'),
        Nat.mod_eq_of_lt hc] at h5
    rw [← Finset.card_product]
    refine Finset.card_nbij' (fun cd => ((cd.1 % M, cd.2 % M), (cd.1 % q, cd.2 % q)))
      (fun x => ((Nat.chineseRemainder co x.1.1 x.2.1 : ℕ),
        (Nat.chineseRemainder co x.1.2 x.2.2 : ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_coe, Finset.mem_product, hS, hT, hU] at h ⊢
      exact ⟨⟨⟨Nat.mod_lt _ hM, Nat.mod_lt _ hM⟩, (hA c d).2 h.2.1⟩,
        ⟨⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩, (hB c d).2 h.2.2⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ h
      simp only [Finset.mem_coe, Finset.mem_product, hS, hT, hU] at h ⊢
      obtain ⟨⟨⟨hx, hy⟩, hAxy⟩, ⟨⟨hu, hv⟩, hBuv⟩⟩ := h
      obtain ⟨e1, e2, e3⟩ := hcr x u hx hu
      obtain ⟨f1, f2, f3⟩ := hcr y v hy hv
      refine ⟨⟨e3, f3⟩, (hA _ _).1 ?_, (hB _ _).1 ?_⟩
      · rw [e1, f1]; exact hAxy
      · rw [e2, f2]; exact hBuv
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_coe, hS] at h
      simp only [huniq c h.1.1, huniq d h.1.2]
    · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ h
      simp only [Finset.mem_coe, Finset.mem_product, hT, hU] at h
      obtain ⟨e1, e2, -⟩ := hcr x u h.1.1.1 h.2.1.1
      obtain ⟨f1, f2, -⟩ := hcr y v h.1.1.2 h.2.1.2
      simp only [e1, e2, f1, f2]
  have hR : ∀ k, ((Finset.range (OMA.S_oeis_a307124.primorialFirst k) ×ˢ
        Finset.range (OMA.S_oeis_a307124.primorialFirst k)).filter (fun cd : ℕ × ℕ =>
        ∀ j < k, cd.2 % Nat.nth Nat.Prime j ≠ cd.1 % Nat.nth Nat.Prime j ∧
          (cd.1 + cd.2) % Nat.nth Nat.Prime j ≠ 0)).card =
      ∏ j ∈ Finset.range k, ((Finset.range (Nat.nth Nat.Prime j) ×ˢ
        Finset.range (Nat.nth Nat.Prime j)).filter (fun cd : ℕ × ℕ =>
        cd.2 % Nat.nth Nat.Prime j ≠ cd.1 % Nat.nth Nat.Prime j ∧
          (cd.1 + cd.2) % Nat.nth Nat.Prime j ≠ 0)).card := by
    intro k
    induction k with
    | zero => simp [OMA.S_oeis_a307124.primorialFirst]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      apply crt (OMA.S_oeis_a307124.primorialFirst k) (Nat.nth Nat.Prime k)
        (fun c d => ∀ j < k, d % Nat.nth Nat.Prime j ≠ c % Nat.nth Nat.Prime j ∧
          (c + d) % Nat.nth Nat.Prime j ≠ 0)
        (fun c d => d % Nat.nth Nat.Prime k ≠ c % Nat.nth Nat.Prime k ∧
          (c + d) % Nat.nth Nat.Prime k ≠ 0)
        _ _ _ (hPpos k) (hpp k).pos (hcop k)
      · intro c d
        exact forall₂_congr fun j hj => hmodinv _ _ c d (hPdvd j k hj)
      · intro c d
        exact hmodinv _ _ c d dvd_rfl
      · intro x
        rw [← hPsucc]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine and_congr_right fun _ =>
          ⟨fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩, fun h j hj => ?_⟩
        rcases Nat.lt_or_ge j k with hjk | hjk
        · exact h.1 j hjk
        · obtain rfl : j = k := by omega
          exact h.2
      · intro x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      · intro x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have hGodd : ∀ q : ℕ, q.Prime → q ≠ 2 →
      ((Finset.range q ×ˢ Finset.range q).filter (fun cd : ℕ × ℕ =>
        cd.2 % q ≠ cd.1 % q ∧ (cd.1 + cd.2) % q ≠ 0)).card = (q - 1) ^ 2 := by
    intro q hq hq2
    have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two hq2)
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
    have key : ∀ x y, x < m + 3 → y < m + 3 →
        ((y % (m + 3) ≠ x % (m + 3) ∧ (x + y) % (m + 3) ≠ 0) ↔
          (y ≠ x ∧ x + y ≠ 0 ∧ x + y ≠ m + 3)) := by
      intro x y hx hy
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
      have h1 := Nat.div_add_mod (x + y) (m + 3)
      have h2 : (x + y) / (m + 3) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have h3 := Nat.mod_lt (x + y) (show 0 < m + 3 by omega)
      generalize (x + y) / (m + 3) = t at h1 h2
      generalize (x + y) % (m + 3) = r at h1 h3 ⊢
      obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      · omega
      · omega
    rw [Finset.filter_congr (fun cd hcd => key cd.1 cd.2
      (Finset.mem_range.1 (Finset.mem_product.1 hcd).1)
      (Finset.mem_range.1 (Finset.mem_product.1 hcd).2)), Finset.card_filter, Finset.sum_product]
    calc _ = ∑ x ∈ Finset.range (m + 3), (if x = 0 then m + 2 else m + 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [← Finset.card_filter]
          split_ifs with hx0
          · subst hx0
            calc _ = ((Finset.range (m + 3)).erase 0).card := by
                  congr 1
                  ext y
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
                  omega
              _ = (Finset.range (m + 3)).card - 1 := Finset.card_erase_of_mem (by simp)
              _ = m + 2 := by have := Finset.card_range (m + 3); omega
          · calc _ = (((Finset.range (m + 3)).erase x).erase (m + 3 - x)).card := by
                  congr 1
                  ext y
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
                  omega
              _ = ((Finset.range (m + 3)).erase x).card - 1 :=
                  Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega)
              _ = (Finset.range (m + 3)).card - 1 - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_range.2 hx)]
              _ = m + 1 := by have := Finset.card_range (m + 3); omega
      _ = (m + 3 - 1) ^ 2 := by
          rw [Finset.sum_range_succ', if_pos (rfl : (0 : ℕ) = 0)]
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range,
            smul_eq_mul]
          rw [show m + 3 - 1 = m + 2 by omega]
          ring
  have hG2 : ((Finset.range 2 ×ˢ Finset.range 2).filter (fun cd : ℕ × ℕ =>
        cd.2 % 2 ≠ cd.1 % 2 ∧ (cd.1 + cd.2) % 2 ≠ 0)).card = 2 := by decide
  have hGQ : ∀ c d : ℕ, OMA.S_oeis_a307124.GoodPair n c d ↔
      ∀ j < n, d % Nat.nth Nat.Prime j ≠ c % Nat.nth Nat.Prime j ∧
        (c + d) % Nat.nth Nat.Prime j ≠ 0 := by
    intro c d
    have tr : ∀ q : ℕ, (¬ (d : ℤ) ≡ (c : ℤ) [ZMOD (q : ℤ)] ∧ ¬ (d : ℤ) ≡ -(c : ℤ) [ZMOD (q : ℤ)]) ↔
        (d % q ≠ c % q ∧ (c + d) % q ≠ 0) := by
      intro q
      rw [Int.natCast_modEq_iff, Int.modEq_iff_dvd,
        show -(c : ℤ) - (d : ℤ) = -((c + d : ℕ) : ℤ) by push_cast; ring, dvd_neg,
        Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
      rfl
    simp only [OMA.S_oeis_a307124.GoodPair, tr]
    constructor
    · intro h j hj
      exact h _ (hpp j) (hmono.monotone (by omega))
    · intro h p hp hle
      have hc := Nat.nth_count hp
      rw [← hc] at hle ⊢
      exact h _ (by have := hmono.le_iff_le.1 hle; omega)
  have harith : OMA.S_oeis_a307124.a n = ∏ j ∈ Finset.range n, ((Finset.range (Nat.nth Nat.Prime j) ×ˢ
        Finset.range (Nat.nth Nat.Prime j)).filter (fun cd : ℕ × ℕ =>
        cd.2 % Nat.nth Nat.Prime j ≠ cd.1 % Nat.nth Nat.Prime j ∧
          (cd.1 + cd.2) % Nat.nth Nat.Prime j ≠ 0)).card := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [OMA.S_oeis_a307124.a, Finset.prod_range_succ', Finset.prod_range_succ', hp0, hG2,
      Finset.prod_congr rfl fun j _ => hGodd _ (hpp (j + 1))
        (by have := hmono (show 0 < j + 1 by omega); rw [hp0] at this; omega),
      Finset.prod_pow, show (2 : ℕ) - 1 = 1 from rfl, mul_one, mul_comm]
  obtain ⟨P, hPdef⟩ : ∃ P, OMA.S_oeis_a307124.primorialFirst n = P := ⟨_, rfl⟩
  have hP0 : 0 < P := hPdef ▸ hPpos n
  have hPdvd' : ∀ j < n, Nat.nth Nat.Prime j ∣ P := fun j hj => hPdef ▸ hPdvd j n hj
  have hb : ∀ x < P, 1 ≤ (if x = 0 then P else x) ∧ (if x = 0 then P else x) ≤ P := by
    intro x hx
    split_ifs <;> omega
  have he : ∀ x < P, (if x = 0 then P else x) % P = x := by
    intro x hx
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt hx
  have he2 : ∀ c, 1 ≤ c → c ≤ P → (if c % P = 0 then P else c % P) = c := by
    intro c h1 h2
    rcases Nat.lt_or_ge c P with h | h
    · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
    · obtain rfl : c = P := by omega
      rw [Nat.mod_self, if_pos rfl]
  rw [harith, ← hR n, hPdef]
  symm
  refine Finset.card_nbij' (fun cd => (cd.1 % P, cd.2 % P))
    (fun cd => (if cd.1 = 0 then P else cd.1, if cd.2 = 0 then P else cd.2)) ?_ ?_ ?_ ?_
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hP0, Nat.mod_lt _ hP0⟩,
      fun j hj => (hmodinv _ _ c d (hPdvd' j hj)).2 ((hGQ c d).1 h.2 j hj)⟩
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hb x h.1.1, hb y h.1.2⟩,
      (hGQ _ _).2 fun j hj => (hmodinv _ P _ _ (hPdvd' j hj)).1 ?_⟩
    rw [he x h.1.1, he y h.1.2]
    exact h.2 j hj
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    simp only [he2 c h.1.1.1 h.1.1.2, he2 d h.1.2.1 h.1.2.2]
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [he x h.1.1, he y h.1.2]
