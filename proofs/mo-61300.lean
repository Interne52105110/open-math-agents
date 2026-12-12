import OMAStatements.S_mo_61300
import Mathlib

/-!
All four parts are elementary finite computations. The custom sums `sumNat`, `sumFin`
are identified with `Finset` sums. On `P^d` the Frobenius map sends the basis
monomial `a` to the monomial `b = (q a_0 - Δ, q a_1, ...)`, so it is injective by
reducedness. For the plane curves each basis monomial of the source either is
`(2,2,2)` (quintic, `m = 1`) or has a coordinate `≥ 3`, and then it is hit by exactly
one branch of the explicit formula.
-/

open OMA.S_mo_61300 in
theorem OMA.solution : type_of% @OMA.S_mo_61300.main := by
  have hsumNat : ∀ (n : ℕ) (f : Fin n → ℕ), sumNat f = ∑ i, f i := by
    intro n
    induction n with
    | zero =>
      intro f
      simp only [sumNat, Finset.univ_eq_empty, Finset.sum_empty]
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_succ, ← ih]
      rfl
  have hsumFin : ∀ (S : Type) [AddCommMonoid S] (n : ℕ) (f : Fin n → S),
      sumFin f = ∑ i, f i := by
    intro S _ n
    induction n with
    | zero =>
      intro f
      simp only [sumFin, Finset.univ_eq_empty, Finset.sum_empty]
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_succ, ← ih]
      rfl
  have hsT : ∀ u v w : ℕ, sumNat (tripleNat u v w) = u + v + w := by
    intro u v w
    rw [hsumNat, Fin.sum_univ_three]
    rfl
  have hrep : ∀ a : Fin 3 → ℕ, a = tripleNat (a 0) (a 1) (a 2) := by
    intro a
    funext i
    fin_cases i <;> rfl
  have e0 : ∀ x y z : ℕ, tripleNat x y z ⟨0, by decide⟩ = x := fun _ _ _ => rfl
  have e1 : ∀ x y z : ℕ, tripleNat x y z ⟨1, by decide⟩ = y := fun _ _ _ => rfl
  have e2 : ∀ x y z : ℕ, tripleNat x y z ⟨2, by decide⟩ = z := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro R _ d p e m Δ _ hΔ hred ξ hξ
    have hpow : ∀ (k : ℕ) (x : R), x ^ (p ^ k) = 0 → x = 0 := by
      intro k
      induction k with
      | zero =>
        intro x hx
        simpa using hx
      | succ k ih =>
        intro x hx
        apply ih
        apply hred
        rw [← pow_mul, ← pow_succ]
        exact hx
    have h0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 := rfl
    have hsN : ∀ f : Fin (d + 1) → ℕ, sumNat f = f 0 + ∑ i : Fin d, f i.succ := by
      intro f
      rw [hsumNat, Fin.sum_univ_succ]
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [frobShiftTopCech, h0]
      rw [ite_eq_right_iff]
      intro hc
      set a : Fin (d + 1) → ℕ :=
        fun i => if i.val = 0 then (b 0 + Δ) / p ^ e else b i / p ^ e
      show ξ a ^ p ^ e = 0
      by_cases hba : IsNegBasis d m a
      swap
      · rw [hξ a hba]
        exact zero_pow (by omega)
      exfalso
      apply hb
      obtain ⟨h1, hs⟩ := hba
      have ha0 : a 0 = (b 0 + Δ) / p ^ e := if_pos rfl
      have has : ∀ i : Fin d, a i.succ = b i.succ / p ^ e :=
        fun i => if_neg (Nat.succ_ne_zero i.val)
      have hb0 : b 0 + Δ = p ^ e * a 0 := by
        rw [ha0]
        exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.1)).symm
      have hbs : ∀ i : Fin d, b i.succ = p ^ e * a i.succ := fun i => by
        rw [has]
        exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hc.2 i))).symm
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · have h10 := h1 0
          have : p ^ e ≤ p ^ e * a 0 := Nat.le_mul_of_pos_right _ h10
          omega
        · have h1j := h1 j.succ
          rw [hbs j]
          exact le_trans h1j (Nat.le_mul_of_pos_left _ (by omega))
      · rw [hsN]
        rw [hsN] at hs
        have hS : ∑ i : Fin d, b i.succ = p ^ e * ∑ i : Fin d, a i.succ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => hbs i
        have hm : p ^ e * m = p ^ e * a 0 + p ^ e * ∑ i : Fin d, a i.succ := by
          rw [← hs, mul_add]
        omega
    · intro hall a
      by_cases hba : IsNegBasis d m a
      swap
      · exact hξ a hba
      obtain ⟨h1, hs⟩ := hba
      apply hpow e
      set b : Fin (d + 1) → ℕ :=
        fun i => if i.val = 0 then p ^ e * a i - Δ else p ^ e * a i
      have hthis := hall b
      simp only [frobShiftTopCech, h0] at hthis
      have hb0 : b 0 = p ^ e * a 0 - Δ := if_pos rfl
      have hbs : ∀ i : Fin d, b i.succ = p ^ e * a i.succ :=
        fun i => if_neg (Nat.succ_ne_zero i.val)
      have hle : Δ ≤ p ^ e * a 0 := le_trans hΔ.le (Nat.le_mul_of_pos_right _ (h1 0))
      have hc : (b 0 + Δ) % p ^ e = 0 ∧ ∀ i : Fin d, b i.succ % p ^ e = 0 :=
        ⟨by rw [hb0, Nat.sub_add_cancel hle, Nat.mul_mod_right],
          fun i => by rw [hbs, Nat.mul_mod_right]⟩
      rw [if_pos hc] at hthis
      have harg : (fun i : Fin (d + 1) =>
          if i.val = 0 then (b 0 + Δ) / p ^ e else b i / p ^ e) = a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [if_pos (show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl), hb0,
            Nat.sub_add_cancel hle, Nat.mul_div_cancel_left _ (by omega)]
        · rw [if_neg (show ((j.succ : Fin (d + 1)) : ℕ) ≠ 0 from Nat.succ_ne_zero j.val), hbs, Nat.mul_div_cancel_left _ (by omega)]
      rw [harg] at hthis
      exact hthis
  · -- Part 2
    intro R _ h2 h01 hred
    have hF1 : ∀ (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x + y + z = 2 * m + 5 → x % 2 = 1 → y % 2 = 0 → z % 2 = 0 →
        frobFermatQuintic m ξ (tripleNat x y z) =
          ξ (tripleNat ((x + 5) / 2) (y / 2) (z / 2)) ^ 2 := by
      intro m ξ x y z hx hy hz hs h1 h2' h3
      simp only [frobFermatQuintic, e0, e1, e2]
      rw [if_pos ⟨hx, hy, hz, hs⟩, if_pos ⟨h1, h2', h3⟩,
        if_neg (show ¬(x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0) by omega),
        if_neg (show ¬(x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1) by omega), add_zero, add_zero]
    have hF2 : ∀ (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x + y + z = 2 * m + 5 → x % 2 = 0 → y % 2 = 1 → z % 2 = 0 →
        frobFermatQuintic m ξ (tripleNat x y z) =
          ξ (tripleNat (x / 2) ((y + 5) / 2) (z / 2)) ^ 2 := by
      intro m ξ x y z hx hy hz hs h1 h2' h3
      simp only [frobFermatQuintic, e0, e1, e2]
      rw [if_pos ⟨hx, hy, hz, hs⟩,
        if_neg (show ¬(x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) by omega), if_pos ⟨h1, h2', h3⟩,
        if_neg (show ¬(x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1) by omega), zero_add, add_zero]
    have hF3 : ∀ (m : ℕ) (ξ : (Fin 3 → ℕ) → R) (x y z : ℕ), 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x + y + z = 2 * m + 5 → x % 2 = 0 → y % 2 = 0 → z % 2 = 1 →
        frobFermatQuintic m ξ (tripleNat x y z) =
          ξ (tripleNat (x / 2) (y / 2) ((z + 5) / 2)) ^ 2 := by
      intro m ξ x y z hx hy hz hs h1 h2' h3
      simp only [frobFermatQuintic, e0, e1, e2]
      rw [if_pos ⟨hx, hy, hz, hs⟩,
        if_neg (show ¬(x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) by omega),
        if_neg (show ¬(x % 2 = 0 ∧ y % 2 = 1 ∧ z % 2 = 0) by omega), if_pos ⟨h1, h2', h3⟩,
        zero_add, zero_add]
    have L1 : ∀ (m : ℕ) (ξ : (Fin 3 → ℕ) → R), IsTopCechClass 2 (m + 5) ξ →
        (∀ b, frobFermatQuintic m ξ b = 0) →
        ∀ u v w : ℕ, (3 ≤ u ∨ 3 ≤ v ∨ 3 ≤ w) → ξ (tripleNat u v w) = 0 := by
      intro m ξ hcl hF u v w huvw
      by_cases hb : IsNegBasis 2 (m + 5) (tripleNat u v w)
      swap
      · exact hcl _ hb
      obtain ⟨h1, hs⟩ := hb
      have hu : 1 ≤ u := h1 0
      have hv : 1 ≤ v := h1 1
      have hw : 1 ≤ w := h1 2
      rw [hsT] at hs
      apply hred
      rcases huvw with h | h | h
      · have hh := hF (tripleNat (2 * u - 5) (2 * v) (2 * w))
        rw [hF1 m ξ (2 * u - 5) (2 * v) (2 * w) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at hh
        rwa [show (2 * u - 5 + 5) / 2 = u by omega, show 2 * v / 2 = v by omega,
          show 2 * w / 2 = w by omega] at hh
      · have hh := hF (tripleNat (2 * u) (2 * v - 5) (2 * w))
        rw [hF2 m ξ (2 * u) (2 * v - 5) (2 * w) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at hh
        rwa [show (2 * v - 5 + 5) / 2 = v by omega, show 2 * u / 2 = u by omega,
          show 2 * w / 2 = w by omega] at hh
      · have hh := hF (tripleNat (2 * u) (2 * v) (2 * w - 5))
        rw [hF3 m ξ (2 * u) (2 * v) (2 * w - 5) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)] at hh
        rwa [show (2 * w - 5 + 5) / 2 = w by omega, show 2 * u / 2 = u by omega,
          show 2 * v / 2 = v by omega] at hh
    have G : ∀ ξ : (Fin 3 → ℕ) → R,
        (∀ u v w : ℕ, (3 ≤ u ∨ 3 ≤ v ∨ 3 ≤ w) → ξ (tripleNat u v w) = 0) →
        ∀ b, frobFermatQuintic 1 ξ b = 0 := by
      intro ξ hz b
      have T : ∀ (P : Prop) [Decidable P] (u v w : ℕ), (P → 3 ≤ u ∨ 3 ≤ v ∨ 3 ≤ w) →
          (if P then ξ (tripleNat u v w) ^ 2 else 0) = 0 := by
        intro P _ u v w h
        by_cases hp : P
        · rw [if_pos hp, hz u v w (h hp)]
          ring
        · rw [if_neg hp]
      simp only [frobFermatQuintic]
      rw [ite_eq_right_iff]
      intro _
      rw [T, T, T, add_zero, add_zero]
      all_goals intro h; omega
    refine ⟨?_, ?_, ?_⟩
    · intro x y z hx hy hz
      have h5 : (5 : R) = 1 := by linear_combination 2 * h2
      have key : ∀ t : R, 5 * t ^ 4 = 0 → t = 0 := by
        intro t ht
        rw [h5, one_mul] at ht
        apply hred
        apply hred
        rw [← pow_mul]
        exact ht
      exact ⟨key x hx, key y hy, key z hz⟩
    · let ξ0 : (Fin 3 → ℕ) → R := fun a => if a = tripleNat 2 2 2 then 1 else 0
      have hz0 : ∀ u v w : ℕ, (3 ≤ u ∨ 3 ≤ v ∨ 3 ≤ w) → ξ0 (tripleNat u v w) = 0 := by
        intro u v w h
        show (if tripleNat u v w = tripleNat 2 2 2 then (1 : R) else 0) = 0
        rw [if_neg]
        intro he
        have f0 : u = 2 := congrFun he 0
        have f1 : v = 2 := congrFun he 1
        have f2 : w = 2 := congrFun he 2
        omega
      refine ⟨ξ0, ?_, ⟨tripleNat 2 2 2, ?_⟩, G ξ0 hz0, ?_⟩
      · intro a ha
        show (if a = tripleNat 2 2 2 then (1 : R) else 0) = 0
        rw [if_neg]
        rintro rfl
        apply ha
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> decide
        · rw [hsT]
      · show (if tripleNat 2 2 2 = tripleNat 2 2 2 then (1 : R) else 0) ≠ 0
        rw [if_pos rfl]
        exact h01
      · intro ξ hξ
        constructor
        · intro hF
          refine ⟨ξ (tripleNat 2 2 2), fun a => ?_⟩
          show ξ a = ξ (tripleNat 2 2 2) * (if a = tripleNat 2 2 2 then (1 : R) else 0)
          by_cases ha : a = tripleNat 2 2 2
          · rw [if_pos ha, mul_one, ha]
          rw [if_neg ha, mul_zero]
          by_cases hb : IsNegBasis 2 6 a
          swap
          · exact hξ a hb
          obtain ⟨h1, hs⟩ := hb
          have ha0 : 1 ≤ a 0 := h1 0
          have ha1 : 1 ≤ a 1 := h1 1
          have ha2 : 1 ≤ a 2 := h1 2
          have hsa : a 0 + a 1 + a 2 = 6 := by
            rw [← hsT, ← hrep a]
            exact hs
          rw [hrep a]
          apply L1 1 ξ hξ hF
          by_contra hcon
          apply ha
          rw [hrep a, show a 0 = 2 by omega, show a 1 = 2 by omega, show a 2 = 2 by omega]
        · rintro ⟨c, hc⟩
          apply G
          intro u v w h
          rw [hc, hz0 u v w h, mul_zero]
    · intro m hm ξ hξ hF a
      by_cases hb : IsNegBasis 2 (m + 5) a
      swap
      · exact hξ a hb
      obtain ⟨h1, hs⟩ := hb
      have ha0 : 1 ≤ a 0 := h1 0
      have ha1 : 1 ≤ a 1 := h1 1
      have ha2 : 1 ≤ a 2 := h1 2
      have hsa : a 0 + a 1 + a 2 = m + 5 := by
        rw [← hsT, ← hrep a]
        exact hs
      rw [hrep a]
      apply L1 m ξ hξ hF
      omega
  · -- Part 3
    intro R _ hred
    have hz : ∀ ξ : (Fin 3 → ℕ) → R, IsTopCechClass 2 3 ξ →
        ∀ u v w : ℕ, (2 ≤ u ∨ 2 ≤ v ∨ 2 ≤ w) → ξ (tripleNat u v w) = 0 := by
      intro ξ hξ u v w h
      apply hξ
      rintro ⟨h1, hs⟩
      have hu : 1 ≤ u := h1 0
      have hv : 1 ≤ v := h1 1
      have hw : 1 ≤ w := h1 2
      rw [hsT] at hs
      omega
    refine ⟨?_, ?_⟩
    · intro ξ hξ b
      have T : ∀ (P : Prop) [Decidable P] (u v w : ℕ), (P → 2 ≤ u ∨ 2 ≤ v ∨ 2 ≤ w) →
          (if P then (1 : R) * ξ (tripleNat u v w) ^ 2 else 0) = 0 := by
        intro P _ u v w h
        by_cases hp : P
        · rw [if_pos hp, hz ξ hξ u v w (h hp)]
          ring
        · rw [if_neg hp]
      simp only [frobPlaneCubic]
      rw [ite_eq_right_iff]
      intro _
      rw [zero_mul, ite_self, add_zero, T, T, T, add_zero, add_zero]
      all_goals intro h; omega
    · intro ξ hξ hF a
      by_cases hb : IsNegBasis 2 3 a
      swap
      · exact hξ a hb
      obtain ⟨h1, hs⟩ := hb
      have ha0 : 1 ≤ a 0 := h1 0
      have ha1 : 1 ≤ a 1 := h1 1
      have ha2 : 1 ≤ a 2 := h1 2
      have hsa : a 0 + a 1 + a 2 = 3 := by
        rw [← hsT, ← hrep a]
        exact hs
      rw [hrep a, show a 0 = 1 by omega, show a 1 = 1 by omega, show a 2 = 1 by omega]
      apply hred
      have hh := hF (tripleNat 1 1 1)
      simp only [frobPlaneCubic, e0, e1, e2] at hh
      norm_num at hh
      exact hh
  · -- Part 4
    refine ⟨?_, ?_⟩
    · intro V z F hF e1' e2' hle x hx
      induction hle with
      | refl => exact hx
      | step _ ih =>
        show F _ (iterMap V F _ x) = z _
        rw [ih, hF]
    · intro R _ n m M φ
      have hdual : ∀ η : Fin m → R, ∀ ξ : Fin n → R,
          sumFin (fun i => η i * semilinearFrob M φ ξ i) =
          sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
        intro η ξ
        simp only [semilinearFrob, cartierTrace, hsumFin, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hinj : (∀ x : R, φ x = 0 → x = 0) →
          (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w) →
          ∀ ξ : Fin n → R, (∀ i, semilinearFrob M φ ξ i = 0) → ∀ j, ξ j = 0 := by
        intro hφ hTr ξ hF j
        obtain ⟨η, hη⟩ := hTr (fun k => if k = j then 1 else 0)
        have key := hdual η ξ
        have lhs : sumFin (fun i => η i * semilinearFrob M φ ξ i) = 0 := by
          rw [hsumFin]
          exact Finset.sum_eq_zero fun i _ => by rw [hF i, mul_zero]
        have rhs : sumFin (fun k => cartierTrace M η k * φ (ξ k)) = φ (ξ j) := by
          rw [hsumFin, hη, Finset.sum_eq_single j]
          · simp
          · intro k _ hk
            simp [hk]
          · intro h
            exact absurd (Finset.mem_univ j) h
        apply hφ
        rw [← rhs, ← key, lhs]
      refine ⟨hdual, hinj, ?_⟩
      intro _ hφ hex hTr
      obtain ⟨ξ, ⟨j, hj⟩, hF⟩ := hex
      exact hj (hinj hφ hTr ξ hF j)
