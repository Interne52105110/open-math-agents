import OMAStatements.S_mo_452473
import Mathlib

/-!
Part 1: pigeonhole on the windows of length `L - 1` at positions `0, …, |α|^(L-1)` of a point
of the SFT gives two equal windows; repeating the block between them gives a periodic point all
of whose `L`-windows already occur in the original point.
Part 2: from `t(2n) = t(n)`, `t(2n+1) = !t(n)` we get the block identity
`t(q 2^a + i) = t(q) xor t(i)` and the absence of three equal consecutive letters, hence the
classical overlap-freeness of `t` (odd periods force an alternating factor of length five, even
periods descend to half the period). An explicit two-sided point is
`n ↦ t(n)` for `n ≥ 0`, `n ↦ t(4^|n| + n)` for `n < 0`; uniform recurrence uses aligned
blocks of length `2^a`. Aperiodicity and Part 1 exclude every SFT. Part 3 follows coordinatewise.
-/

open OMA.S_mo_452473 in
theorem OMA.solution : type_of% @OMA.S_mo_452473.main := by
  have sft : ∀ (α : Type) [Fintype α] (L : ℕ) (_hL : 1 ≤ L)
      (allowed : Set (Fin L → α)) (X : Set (ℤ → α)),
      IsSFT1D L allowed X → X.Nonempty →
      ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
        ∀ n : ℤ, y (n + p) = y n := by
    intro α _ L _ allowed X hX ⟨x, hxX⟩
    subst hX
    have hxw : ∀ n : ℤ, (fun i : Fin L => x (n + i.val)) ∈ allowed := hxX
    let f : Fin (Fintype.card α ^ (L - 1) + 1) → (Fin (L - 1) → α) :=
      fun j i => x (j.val + i.val)
    have hcard : Fintype.card (Fin (L - 1) → α) <
        Fintype.card (Fin (Fintype.card α ^ (L - 1) + 1)) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    obtain ⟨j1, j2, h12, hj2, hw⟩ : ∃ j1 j2 : ℕ, j1 < j2 ∧ j2 ≤ Fintype.card α ^ (L - 1) ∧
        ∀ i : ℕ, i < L - 1 → x (j1 + i) = x (j2 + i) := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a.val, b.val, h, by omega, fun i hi => congrFun hfab ⟨i, hi⟩⟩
      · exact ⟨b.val, a.val, h, by omega, fun i hi => (congrFun hfab ⟨i, hi⟩).symm⟩
    have hper : ∀ t : ℕ, t < (j2 - j1) + (L - 1) →
        x (j1 + t) = x (j1 + ((t : ℤ) % ((j2 - j1 : ℕ) : ℤ))) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
      intro ht
      by_cases htp : t < j2 - j1
      · rw [Int.emod_eq_of_lt (a := (t : ℤ)) (b := ((j2 - j1 : ℕ) : ℤ)) (by omega) (by omega)]
      · have h1 := ih (t - (j2 - j1)) (by omega) (by omega)
        have h2 := hw (t - (j2 - j1)) (by omega)
        have hm : ((t - (j2 - j1) : ℕ) : ℤ) % ((j2 - j1 : ℕ) : ℤ) =
            (t : ℤ) % ((j2 - j1 : ℕ) : ℤ) := by
          rw [← Int.add_emod_right]
          congr 1
          omega
        rw [show (j1 : ℤ) + (t : ℤ) = (j2 : ℤ) + ((t - (j2 - j1) : ℕ) : ℤ) by omega, ← h2, h1, hm]
    refine ⟨fun n => x (j1 + (n - j1) % ((j2 - j1 : ℕ) : ℤ)), ?_, j2 - j1, by omega, by omega,
      fun n => ?_⟩
    · show ∀ n : ℤ, (fun i : Fin L => x (j1 + (n + i.val - j1) % ((j2 - j1 : ℕ) : ℤ))) ∈ allowed
      intro n
      have hR0 : 0 ≤ (n - j1) % ((j2 - j1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
      have hR1 : (n - j1) % ((j2 - j1 : ℕ) : ℤ) < ((j2 - j1 : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
      have hfun : (fun i : Fin L => x (j1 + (n + i.val - j1) % ((j2 - j1 : ℕ) : ℤ))) =
          fun i : Fin L => x ((j1 + (n - j1) % ((j2 - j1 : ℕ) : ℤ)) + i.val) := by
        funext i
        have hi := i.isLt
        have h := hper ((((n - j1) % ((j2 - j1 : ℕ) : ℤ)) + i.val).toNat) (by omega)
        rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ (n - j1) % ((j2 - j1 : ℕ) : ℤ) + i.val by omega)]
          at h
        rw [add_assoc, h, show n + (i.val : ℤ) - j1 = (n - j1) + i.val by ring,
          Int.emod_add_emod]
      rw [hfun]
      exact hxw _
    · show x (j1 + (n + ((j2 - j1 : ℕ) : ℤ) - j1) % ((j2 - j1 : ℕ) : ℤ)) =
        x (j1 + (n - j1) % ((j2 - j1 : ℕ) : ℤ))
      rw [show n + ((j2 - j1 : ℕ) : ℤ) - j1 = (n - j1) + ((j2 - j1 : ℕ) : ℤ) by ring,
        Int.add_emod_right]
  have t0 : thueMorse 0 = false := thueMorse.eq_1
  have tO : ∀ n, thueMorse (2 * n + 1) = !thueMorse n := by
    intro n
    rw [thueMorse.eq_2, if_neg (show ¬ ((2 * n + 1) % 2 = 0) by omega),
      show (2 * n + 1) / 2 = n by omega]
  have tE : ∀ n, thueMorse (2 * n) = thueMorse n := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, thueMorse.eq_2,
        if_pos (show (2 * n + 1 + 1) % 2 = 0 by omega), show (2 * n + 1 + 1) / 2 = n + 1 by omega]
  have t1 : thueMorse 1 = true := by
    have h := tO 0
    rw [t0] at h
    exact h
  have t2 : thueMorse 2 = true := by
    have h := tE 1
    rw [t1] at h
    exact h
  have t3 : thueMorse 3 = false := by
    have h := tO 1
    rw [t1] at h
    exact h
  have t5 : thueMorse 5 = false := by
    have h := tO 2
    rw [t2] at h
    exact h
  have t6 : thueMorse 6 = false := by
    have h := tE 3
    rw [t3] at h
    exact h
  have blk : ∀ a q i, i < 2 ^ a →
      thueMorse (q * 2 ^ a + i) = xor (thueMorse q) (thueMorse i) := by
    intro a
    induction a with
    | zero =>
      intro q i hi
      obtain rfl : i = 0 := by simp at hi; omega
      simp [t0]
    | succ a ih =>
      intro q i hi
      rw [pow_succ] at hi
      obtain ⟨i', rfl | rfl⟩ : ∃ i', i = 2 * i' ∨ i = 2 * i' + 1 := ⟨i / 2, by omega⟩
      · rw [show q * 2 ^ (a + 1) + 2 * i' = 2 * (q * 2 ^ a + i') by ring, tE, tE,
          ih q i' (by omega)]
      · rw [show q * 2 ^ (a + 1) + (2 * i' + 1) = 2 * (q * 2 ^ a + i') + 1 by ring, tO, tO,
          ih q i' (by omega)]
        cases thueMorse q <;> cases thueMorse i' <;> rfl
  have no3 : ∀ c, thueMorse c = thueMorse (c + 1) → thueMorse (c + 1) = thueMorse (c + 2) →
      False := by
    intro c h1 h2
    obtain ⟨d, rfl | rfl⟩ : ∃ d, c = 2 * d ∨ c = 2 * d + 1 := ⟨c / 2, by omega⟩
    · rw [tE, tO] at h1
      revert h1
      cases thueMorse d <;> decide
    · rw [show 2 * d + 1 + 1 = 2 * (d + 1) by ring, show 2 * d + 1 + 2 = 2 * (d + 1) + 1 by ring,
        tE, tO] at h2
      revert h2
      cases thueMorse (d + 1) <;> decide
  have ovf : ∀ p, 0 < p → ∀ m, ∃ i ≤ p, thueMorse (m + i) ≠ thueMorse (m + p + i) := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
    intro hp m
    by_contra hcon
    have H' : ∀ i ≤ p, thueMorse (m + p + i) = thueMorse (m + i) := by
      intro i hi
      by_contra h
      exact hcon ⟨i, hi, fun h' => h h'.symm⟩
    obtain ⟨q, rfl | rfl⟩ : ∃ q, p = 2 * q ∨ p = 2 * q + 1 := ⟨p / 2, by omega⟩
    · obtain ⟨m', rfl | rfl⟩ : ∃ m', m = 2 * m' ∨ m = 2 * m' + 1 := ⟨m / 2, by omega⟩
      · obtain ⟨i, hi, hne⟩ := ih q (by omega) (by omega) m'
        have h := H' (2 * i) (by omega)
        rw [show 2 * m' + 2 * q + 2 * i = 2 * (m' + q + i) by ring,
          show 2 * m' + 2 * i = 2 * (m' + i) by ring, tE, tE] at h
        exact hne h.symm
      · obtain ⟨i, hi, hne⟩ := ih q (by omega) (by omega) m'
        have h := H' (2 * i) (by omega)
        rw [show 2 * m' + 1 + 2 * q + 2 * i = 2 * (m' + q + i) + 1 by ring,
          show 2 * m' + 1 + 2 * i = 2 * (m' + i) + 1 by ring, tO, tO] at h
        exact hne (Bool.not_inj h).symm
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · have h0 := H' 0 (by omega)
        have h1 := H' 1 (by omega)
        exact no3 m (by simpa using h0.symm) (by simpa using h1.symm)
      · have alt1 : ∀ j, j < 2 * q + 1 → thueMorse (m + j) ≠ thueMorse (m + j + 1) := by
          intro j hj heq
          obtain ⟨d, hd | hd⟩ : ∃ d, m + j = 2 * d ∨ m + j = 2 * d + 1 :=
            ⟨(m + j) / 2, by omega⟩
          · rw [hd, tE, tO] at heq
            revert heq
            cases thueMorse d <;> decide
          · have k : thueMorse (m + (2 * q + 1) + j) =
                thueMorse (m + (2 * q + 1) + (j + 1)) := by
              rw [H' j (by omega), H' (j + 1) (by omega)]
              exact heq
            rw [show m + (2 * q + 1) + j = 2 * (d + q + 1) by omega,
              show m + (2 * q + 1) + (j + 1) = 2 * (d + q + 1) + 1 by omega, tE, tO] at k
            revert k
            cases thueMorse (d + q + 1) <;> decide
        have alt2 : ∀ j, j < 2 * (2 * q + 1) → thueMorse (m + j) ≠ thueMorse (m + j + 1) := by
          intro j hj
          by_cases hjp : j < 2 * q + 1
          · exact alt1 j hjp
          · have e1 : m + j = m + (2 * q + 1) + (j - (2 * q + 1)) := by omega
            have e2 : m + j + 1 = m + (2 * q + 1) + (j - (2 * q + 1) + 1) := by omega
            rw [e2, e1, H' (j - (2 * q + 1)) (by omega), H' (j - (2 * q + 1) + 1) (by omega)]
            exact alt1 _ (by omega)
        obtain ⟨d, hd⟩ : ∃ d, m ≤ 2 * d ∧ 2 * d ≤ m + 1 := ⟨(m + 1) / 2, by omega, by omega⟩
        have a1 := alt2 (2 * d + 1 - m) (by omega)
        have a2 := alt2 (2 * d + 3 - m) (by omega)
        rw [show m + (2 * d + 1 - m) = 2 * d + 1 by omega,
          show 2 * d + 1 + 1 = 2 * (d + 1) by ring, tO, tE] at a1
        rw [show m + (2 * d + 3 - m) = 2 * (d + 1) + 1 by omega,
          show 2 * (d + 1) + 1 + 1 = 2 * (d + 2) by ring, tO, tE] at a2
        apply no3 d
        · revert a1
          cases thueMorse d <;> cases thueMorse (d + 1) <;> decide
        · revert a2
          cases thueMorse (d + 1) <;> cases thueMorse (d + 2) <;> decide
  have indep : ∀ b c j : ℕ, 1 ≤ j → j ≤ 2 ^ (2 * b) →
      thueMorse (2 ^ (2 * (b + c)) - j) = thueMorse (2 ^ (2 * b) - j) := by
    intro b c j hj1 hj2
    induction c with
    | zero => rfl
    | succ c ih =>
      have hle : 2 ^ (2 * b) ≤ 2 ^ (2 * (b + c)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 2 ^ (2 * (b + (c + 1))) = 2 ^ (2 * (b + c)) * 4 := by
        rw [show 2 * (b + (c + 1)) = 2 * (b + c) + 2 by ring, pow_add]
        norm_num
      rw [e, show 2 ^ (2 * (b + c)) * 4 - j = 3 * 2 ^ (2 * (b + c)) + (2 ^ (2 * (b + c)) - j)
        by omega, blk (2 * (b + c)) 3 (2 ^ (2 * (b + c)) - j) (by omega), t3, Bool.false_xor, ih]
  obtain ⟨xs, hxs⟩ : ∃ xs : ℤ → Bool, ∀ n, xs n =
      if 0 ≤ n then thueMorse n.toNat else thueMorse (2 ^ (2 * n.natAbs) - n.natAbs) :=
    ⟨_, fun _ => rfl⟩
  have xwin : ∀ (b : ℕ) (n : ℤ), n.natAbs ≤ b →
      xs n = thueMorse ((((6 * 2 ^ (2 * b) : ℕ) : ℤ) + n).toNat) := by
    intro b n hnb
    have hb : b < 2 ^ (2 * b) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hxs]
    split_ifs with hn
    · rw [show ((((6 * 2 ^ (2 * b) : ℕ) : ℤ) + n).toNat) = 6 * 2 ^ (2 * b) + n.toNat by omega,
        blk (2 * b) 6 n.toNat (by omega), t6, Bool.false_xor]
    · have hle' : n.natAbs ≤ 2 ^ (2 * n.natAbs) :=
        (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))).le
      have h1 := indep n.natAbs (b - n.natAbs) n.natAbs (by omega) hle'
      rw [show n.natAbs + (b - n.natAbs) = b by omega] at h1
      rw [← h1, show ((((6 * 2 ^ (2 * b) : ℕ) : ℤ) + n).toNat) =
          5 * 2 ^ (2 * b) + (2 ^ (2 * b) - n.natAbs) by omega,
        blk (2 * b) 5 (2 ^ (2 * b) - n.natAbs) (by omega), t5, Bool.false_xor]
  have xsMem : xs ∈ thueMorseSubshift := by
    show ∀ (m : ℤ) (len : ℕ), ∃ k : ℕ, ∀ i : Fin len, xs (m + i.val) = thueMorse (k + i.val)
    intro m len
    have hb : m.natAbs + len < 2 ^ (2 * (m.natAbs + len)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine ⟨((((6 * 2 ^ (2 * (m.natAbs + len)) : ℕ) : ℤ) + m).toNat), fun i => ?_⟩
    have hi := i.isLt
    rw [xwin (m.natAbs + len) (m + i.val) (by omega)]
    congr 1
    omega
  have ovfX : ∀ x ∈ thueMorseSubshift, IsOverlapFree x := by
    intro x hx m p hp
    obtain ⟨k, hk⟩ := hx m (2 * p + 1)
    obtain ⟨i, hi, hne⟩ := ovf p hp k
    refine ⟨i, hi, fun h => hne ?_⟩
    have h1 : x (m + (i : ℤ)) = thueMorse (k + i) := hk ⟨i, by omega⟩
    have h2 : x (m + ((p + i : ℕ) : ℤ)) = thueMorse (k + p + i) := by
      rw [add_assoc]
      exact hk ⟨p + i, by omega⟩
    rw [← h1, ← h2, h]
    congr 1
    push_cast
    ring
  have aper : ∀ x ∈ thueMorseSubshift, ∀ p : ℤ, p ≠ 0 → ∃ m, x (m + p) ≠ x m := by
    intro x hx p hp
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · obtain ⟨i, _, hne⟩ := ovfX x hx 0 (-p).toNat (by omega)
      refine ⟨(i : ℤ) - p, fun h => hne ?_⟩
      rw [show (0 : ℤ) + (i : ℤ) = (i : ℤ) - p + p by ring,
        show (0 : ℤ) + ((-p).toNat : ℤ) + (i : ℤ) = (i : ℤ) - p by omega]
      exact h
    · obtain ⟨i, _, hne⟩ := ovfX x hx 0 p.toNat (by omega)
      refine ⟨(i : ℤ), fun h => hne ?_⟩
      rw [show (0 : ℤ) + (i : ℤ) = (i : ℤ) by ring,
        show (0 : ℤ) + (p.toNat : ℤ) + (i : ℤ) = (i : ℤ) + p by omega]
      exact h.symm
  refine ⟨sft, ⟨fun n => ⟨by rw [tE]; rfl, by rw [tO]; rfl⟩, ⟨xs, xsMem⟩, ?_, ?_,
    fun x hx => ⟨ovfX x hx, ?_⟩, ?_⟩,
    ⟨⟨fun mn => (xs mn.1, xs mn.2), xs, xsMem, xs, xsMem, fun _ _ => rfl⟩, ?_⟩⟩
  · intro x hx s
    show ∀ (m : ℤ) (len : ℕ), ∃ k : ℕ, ∀ i : Fin len, x (m + i.val + s) = thueMorse (k + i.val)
    intro m len
    obtain ⟨k, hk⟩ := hx (m + s) len
    refine ⟨k, fun i => ?_⟩
    rw [← hk i]
    congr 1
    ring
  · intro k₀ len
    have hP : k₀ + len < 2 ^ (k₀ + len) := Nat.lt_two_pow_self
    refine ⟨4 * 2 ^ (k₀ + len), fun x hx m => ?_⟩
    obtain ⟨k, hk⟩ := hx m (4 * 2 ^ (k₀ + len))
    have hdm := Nat.div_add_mod' k (2 ^ (k₀ + len))
    have hmod := Nat.mod_lt k (show 2 ^ (k₀ + len) > 0 by positivity)
    obtain ⟨c, hc1, hc3, hc⟩ : ∃ c, 1 ≤ c ∧ c ≤ 3 ∧
        thueMorse (k / 2 ^ (k₀ + len) + c) = false := by
      cases h1 : thueMorse (k / 2 ^ (k₀ + len) + 1)
      · exact ⟨1, le_refl _, by norm_num, h1⟩
      cases h2 : thueMorse (k / 2 ^ (k₀ + len) + 2)
      · exact ⟨2, by norm_num, by norm_num, h2⟩
      cases h3 : thueMorse (k / 2 ^ (k₀ + len) + 3)
      · exact ⟨3, by norm_num, le_refl _, h3⟩
      exact (no3 (k / 2 ^ (k₀ + len) + 1) (h1.trans h2.symm) (h2.trans h3.symm)).elim
    have hcP1 : 1 * 2 ^ (k₀ + len) ≤ c * 2 ^ (k₀ + len) := Nat.mul_le_mul_right _ hc1
    have hcP3 : c * 2 ^ (k₀ + len) ≤ 3 * 2 ^ (k₀ + len) := Nat.mul_le_mul_right _ hc3
    have e : (k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) =
        k / 2 ^ (k₀ + len) * 2 ^ (k₀ + len) + c * 2 ^ (k₀ + len) := by ring
    refine ⟨(k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) + k₀ - k, by omega, fun i => ?_⟩
    have hi := i.isLt
    have h2 : x (m + (((k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) + k₀ - k + i.val : ℕ) : ℤ)) =
        thueMorse (k + ((k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) + k₀ - k + i.val)) :=
      hk ⟨_, by omega⟩
    rw [add_assoc, ← Nat.cast_add, h2,
      show k + ((k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) + k₀ - k + i.val) =
        (k / 2 ^ (k₀ + len) + c) * 2 ^ (k₀ + len) + (k₀ + i.val) by omega,
      blk (k₀ + len) (k / 2 ^ (k₀ + len) + c) (k₀ + i.val) (by omega), hc, Bool.false_xor]
  · rintro ⟨p, hp, hper⟩
    obtain ⟨i, _, hne⟩ := ovfX x hx 0 p hp
    apply hne
    rw [show (0 : ℤ) + (p : ℤ) + (i : ℤ) = (i : ℤ) + p by ring, hper, zero_add]
  · intro L hL allowed hSFT
    obtain ⟨y, hy, p, hp1, _, hper⟩ := sft Bool L hL allowed thueMorseSubshift hSFT ⟨xs, xsMem⟩
    obtain ⟨i, _, hne⟩ := ovfX y hy 0 p hp1
    apply hne
    rw [show (0 : ℤ) + (p : ℤ) + (i : ℤ) = (i : ℤ) + p by ring, hper, zero_add]
  · rintro x ⟨u, hu, v, hv, hx⟩ p q hpq
    rcases hpq with hp | hq
    · obtain ⟨m, hm⟩ := aper u hu p hp
      refine ⟨m, 0, fun h => hm ?_⟩
      rw [hx, hx] at h
      exact congrArg Prod.fst h
    · obtain ⟨n, hn⟩ := aper v hv q hq
      refine ⟨0, n, fun h => hn ?_⟩
      rw [hx, hx] at h
      exact congrArg Prod.snd h
