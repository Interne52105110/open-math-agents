import OMAStatements.S_mo_387116
import Mathlib

/-!
Part 1 is an induction on the homotopy relation. Parts 2 and 3 are degree arguments: a
left-nested sum with at most one nonzero term equals that term (this only uses the two
zero laws of addition), so the coefficient of a product at the sum of the top (or bottom)
nonzero indices of the factors is the product of the two extreme coefficients. Over a
domain this forces a unit polynomial to be constant, and over the integers it forces a
divisor of a monomial to be a signed monomial. The dual-number example is a computation.
-/

open OMA.S_mo_387116 in
theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  have p1a : ∀ (M H : Type) (ev0 ev1 : H → M), (∀ h : H, ev0 h = ev1 h) →
      ∀ f g : M, A1Homotopy ev0 ev1 f g ↔ f = g := by
    intro M H ev0 ev1 hr f g
    constructor
    · intro h
      induction h with
      | refl f => rfl
      | step h => exact hr h
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl
      exact A1Homotopy.refl f
  have p1c : ∀ f g : Int, ∃ H : Int → Int, H 0 = f ∧ H 1 = g :=
    fun f g => ⟨fun t => if t = 0 then f else g, if_pos rfl, if_neg one_ne_zero⟩
  have single : ∀ (A : Type) (R : RingData A), (∀ x, R.add R.zero x = x) →
      (∀ x, R.add x R.zero = x) → ∀ (a : Nat) (f : Nat → A) (n : Nat),
      (∀ k, k < n → k ≠ a → f k = R.zero) →
      finSum R n f = if a < n then f a else R.zero := by
    intro A R h0l h0r a f n
    induction n with
    | zero =>
      intro _
      rw [if_neg (Nat.not_lt_zero a)]
      rfl
    | succ n ih =>
      intro hf
      have ih' := ih (fun k hk hka => hf k (Nat.lt_succ_of_lt hk) hka)
      show R.add (finSum R n f) (f n) = _
      rw [ih']
      by_cases han : a < n
      · rw [if_pos han, if_pos (show a < n + 1 by omega),
          hf n (Nat.lt_succ_self n) (Nat.ne_of_gt han), h0r]
      · by_cases hna : a = n
        · rw [if_neg han, if_pos (show a < n + 1 by omega), h0l, hna]
        · rw [if_neg han, if_neg (show ¬ a < n + 1 by omega),
            hf n (Nat.lt_succ_self n) (fun h => hna h.symm), h0l]
  have top : ∀ (A : Type) (z : A) (r : Nat → A) (d : Nat), (∀ k, d < k → r k = z) →
      (∃ k, r k ≠ z) → ∃ a, r a ≠ z ∧ ∀ k, a < k → r k = z := by
    intro A z r d
    induction d with
    | zero =>
      intro hd hex
      obtain ⟨k, hk⟩ := hex
      refine ⟨0, ?_, hd⟩
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk
        exact hk
      · exact absurd (hd k h) hk
    | succ d ih =>
      intro hd hex
      by_cases hz : r (d + 1) = z
      · refine ih (fun k hk => ?_) hex
        rcases Nat.lt_or_ge (d + 1) k with h | h
        · exact hd k h
        · have hkd : k = d + 1 := by omega
          rw [hkd]
          exact hz
      · exact ⟨d + 1, hz, hd⟩
  have bot : ∀ (A : Type) (z : A) (r : Nat → A), (∃ k, r k ≠ z) →
      ∃ a, r a ≠ z ∧ ∀ k, k < a → r k = z := by
    intro A z r hex
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have p2a : ∀ (A : Type) (RA : RingData A), IsDomain RA →
      ∀ (dp dq : Nat) (p q : Nat → A), HasDegLe RA dp p → HasDegLe RA dq q →
      polyMul RA p q = polyMono RA 0 →
      (∀ k : Nat, 1 ≤ k → p k = RA.zero) ∧ eval1 RA dp p = p 0 := by
    intro A RA hdom dp dq p q hp hq hpq
    obtain ⟨h0l, h0r, hm0l, hm0r, h10, hnz⟩ := hdom
    have h00 : RA.mul (p 0) (q 0) = RA.one := by
      have hc := congrFun hpq 0
      have e : polyMul RA p q 0 = RA.add RA.zero (RA.mul (p 0) (q 0)) := rfl
      rw [e, h0l] at hc
      exact hc
    have hq0 : q 0 ≠ RA.zero := by
      intro h
      rw [h, hm0r] at h00
      exact h10 h00.symm
    have hp0 : p 0 ≠ RA.zero := by
      intro h
      rw [h, hm0l] at h00
      exact h10 h00.symm
    have hconst : ∀ k : Nat, 1 ≤ k → p k = RA.zero := by
      by_contra hcon
      obtain ⟨a, hpa, hatop⟩ := top A RA.zero p dp hp ⟨0, hp0⟩
      obtain ⟨b, hqb, hbtop⟩ := top A RA.zero q dq hq ⟨0, hq0⟩
      have ha : 1 ≤ a := by
        by_contra ha0
        apply hcon
        intro k hk
        exact hatop k (by omega)
      have hz : ∀ k, k < a + b + 1 → k ≠ a →
          RA.mul (p k) (q (a + b - k)) = RA.zero := by
        intro k _ hka
        rcases Nat.lt_or_gt_of_ne hka with h | h
        · rw [hbtop (a + b - k) (by omega), hm0r]
        · rw [hatop k h, hm0l]
      have hs := single A RA h0l h0r a (fun k => RA.mul (p k) (q (a + b - k))) (a + b + 1) hz
      rw [if_pos (show a < a + b + 1 by omega)] at hs
      have hc := congrFun hpq (a + b)
      have hmono : polyMono RA 0 (a + b) = RA.zero := if_neg (show ¬ a + b = 0 by omega)
      have hfin : RA.mul (p a) (q (a + b - a)) = RA.zero := hs.symm.trans (hc.trans hmono)
      rw [Nat.add_sub_cancel_left] at hfin
      rcases hnz _ _ hfin with h | h
      · exact hpa h
      · exact hqb h
    have hev : eval1 RA dp p = p 0 := by
      have hs := single A RA h0l h0r 0 p (dp + 1) (fun k _ hk => hconst k (by omega))
      rw [if_pos (show 0 < dp + 1 by omega)] at hs
      exact hs
    exact ⟨hconst, hev⟩
  have p2b1 : polyMul dualIntRing nonRedUnit nonRedUnitInv = polyMono dualIntRing 0 := by
    have d0l : ∀ x : Int × Int, dualIntRing.add dualIntRing.zero x = x := by
      intro x
      show ((0 : Int) + x.1, (0 : Int) + x.2) = x
      simp
    have d0r : ∀ x : Int × Int, dualIntRing.add x dualIntRing.zero = x := by
      intro x
      show (x.1 + (0 : Int), x.2 + (0 : Int)) = x
      simp
    have dml : ∀ x : Int × Int, dualIntRing.mul (0, 0) x = dualIntRing.zero := by
      intro x
      show ((0 : Int) * x.1, (0 : Int) * x.2 + (0 : Int) * x.1) = ((0 : Int), (0 : Int))
      simp
    have dmr : ∀ x : Int × Int, dualIntRing.mul x (0, 0) = dualIntRing.zero := by
      intro x
      show (x.1 * (0 : Int), x.1 * (0 : Int) + x.2 * (0 : Int)) = ((0 : Int), (0 : Int))
      simp
    have hu : ∀ k, 2 ≤ k → nonRedUnit k = (0, 0) := by
      intro k hk
      unfold nonRedUnit
      rw [if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k = 1 by omega)]
    have hui : ∀ k, 2 ≤ k → nonRedUnitInv k = (0, 0) := by
      intro k hk
      unfold nonRedUnitInv
      rw [if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k = 1 by omega)]
    funext n
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · have hz : ∀ k, k < n + 3 + 1 → k ≠ n + 4 →
          dualIntRing.mul (nonRedUnit k) (nonRedUnitInv (n + 3 - k)) = dualIntRing.zero := by
        intro k _ _
        rcases Nat.lt_or_ge k 2 with h | h
        · rw [hui (n + 3 - k) (by omega), dmr]
        · rw [hu k h, dml]
      have hs := single (Int × Int) dualIntRing d0l d0r (n + 4)
        (fun k => dualIntRing.mul (nonRedUnit k) (nonRedUnitInv (n + 3 - k))) (n + 3 + 1) hz
      rw [if_neg (show ¬ n + 4 < n + 3 + 1 by omega)] at hs
      have hm : polyMono dualIntRing 0 (n + 3) = dualIntRing.zero :=
        if_neg (show ¬ n + 3 = 0 by omega)
      exact hs.trans hm.symm
  have p2b2 : eval1 dualIntRing 1 nonRedUnit ≠ nonRedUnit 0 := by decide
  have p3 : ∀ (m dp dq : Nat) (p q : Nat → Int),
      HasDegLe intRing dp p → HasDegLe intRing dq q →
      polyMul intRing p q = polyMono intRing m →
      ∃ (k : Nat) (c : Int), (c = 1 ∨ c = -1) ∧ ∀ j : Nat, p j = if j = k then c else 0 := by
    intro m dp dq p q hp hq hpq
    have i0l : ∀ x : Int, intRing.add intRing.zero x = x := fun x => Int.zero_add x
    have i0r : ∀ x : Int, intRing.add x intRing.zero = x := fun x => Int.add_zero x
    have hpne : ∃ k, p k ≠ 0 := by
      by_contra hcon
      have hall : ∀ k, p k = 0 := fun k => not_not.mp fun h => hcon ⟨k, h⟩
      have hz : ∀ k, k < m + 1 → k ≠ m + 1 → p k * q (m - k) = 0 := by
        intro k _ _
        rw [hall k, Int.zero_mul]
      have hs := single Int intRing i0l i0r (m + 1)
        (fun k => intRing.mul (p k) (q (m - k))) (m + 1) hz
      rw [if_neg (show ¬ m + 1 < m + 1 by omega)] at hs
      have hc := congrFun hpq m
      have hm : polyMono intRing m m = 1 := if_pos rfl
      have h01 : (0 : Int) = 1 := hs.symm.trans (hc.trans hm)
      omega
    have hqne : ∃ k, q k ≠ 0 := by
      by_contra hcon
      have hall : ∀ k, q k = 0 := fun k => not_not.mp fun h => hcon ⟨k, h⟩
      have hz : ∀ k, k < m + 1 → k ≠ m + 1 → p k * q (m - k) = 0 := by
        intro k _ _
        rw [hall (m - k), Int.mul_zero]
      have hs := single Int intRing i0l i0r (m + 1)
        (fun k => intRing.mul (p k) (q (m - k))) (m + 1) hz
      rw [if_neg (show ¬ m + 1 < m + 1 by omega)] at hs
      have hc := congrFun hpq m
      have hm : polyMono intRing m m = 1 := if_pos rfl
      have h01 : (0 : Int) = 1 := hs.symm.trans (hc.trans hm)
      omega
    obtain ⟨a, hpa, hatop⟩ := top Int 0 p dp hp hpne
    obtain ⟨b, hqb, hbtop⟩ := top Int 0 q dq hq hqne
    obtain ⟨a', hpa', habot⟩ := bot Int 0 p hpne
    obtain ⟨b', hqb', hbbot⟩ := bot Int 0 q hqne
    have coef : ∀ a b : Nat, (∀ k, k < a + b + 1 → k ≠ a → p k * q (a + b - k) = 0) →
        p a * q b ≠ 0 → a + b = m ∧ p a * q b = 1 := by
      intro a b hz hne
      have hs := single Int intRing i0l i0r a
        (fun k => intRing.mul (p k) (q (a + b - k))) (a + b + 1) hz
      rw [if_pos (show a < a + b + 1 by omega)] at hs
      have hc := congrFun hpq (a + b)
      have hval : p a * q (a + b - a) = polyMono intRing m (a + b) := hs.symm.trans hc
      rw [Nat.add_sub_cancel_left] at hval
      by_cases hm : a + b = m
      · refine ⟨hm, ?_⟩
        rw [hval]
        exact if_pos hm
      · exfalso
        apply hne
        rw [hval]
        exact if_neg hm
    have h1 := coef a b (by
      intro k _ hka
      rcases Nat.lt_or_gt_of_ne hka with h | h
      · rw [hbtop (a + b - k) (by omega), Int.mul_zero]
      · rw [hatop k h, Int.zero_mul]) (mul_ne_zero hpa hqb)
    have h2 := coef a' b' (by
      intro k _ hka
      rcases Nat.lt_or_gt_of_ne hka with h | h
      · rw [habot k h, Int.zero_mul]
      · rw [hbbot (a' + b' - k) (by omega), Int.mul_zero]) (mul_ne_zero hpa' hqb')
    have haa : a' ≤ a := by
      by_contra h
      exact hpa (habot a (by omega))
    have hbb : b' ≤ b := by
      by_contra h
      exact hqb (hbbot b (by omega))
    have hae : a' = a := by omega
    refine ⟨a, p a, Int.eq_one_or_neg_one_of_mul_eq_one h1.2, fun j => ?_⟩
    by_cases hj : j = a
    · rw [if_pos hj, hj]
    · rw [if_neg hj]
      rcases Nat.lt_or_gt_of_ne hj with h | h
      · exact habot j (by omega)
      · exact hatop j h
  exact ⟨⟨fun ev0 ev1 => p1a _ _ ev0 ev1,
      fun {M H} n ev0 ev1 hr f g => p1a (Fin n → M) (Fin n → H)
        (fun (hs : Fin n → H) (i : Fin n) => ev0 (hs i))
        (fun (hs : Fin n → H) (i : Fin n) => ev1 (hs i))
        (fun hs => funext fun i => hr (hs i)) f g, p1c⟩,
    ⟨fun RA => p2a _ RA, p2b1, p2b2⟩, p3⟩
