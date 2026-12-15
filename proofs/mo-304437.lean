import OMAStatements.S_mo_304437
import Mathlib

/-!
Project formal power series to bounded coefficient tuples and verify the inverse
recurrence. Cancel the kernel class along each resolution. Multiplication by
the linear denominator gives the final coefficient recurrence.
-/

set_option maxHeartbeats 800000 in
open OMA.S_mo_304437 in
theorem OMA.solution : type_of% @OMA.S_mo_304437.main := by
  let proj (n : ℕ) (f : PowerSeries ℤ) : ChowPn n := fun i => PowerSeries.coeff i.val f
  have sur (n : ℕ) (f : ChowPn n) : ∃ p, proj n p = f := by
    refine ⟨PowerSeries.mk (coeffOrZero f), ?_⟩
    funext i
    simp [proj, coeffOrZero, Nat.le_of_lt_succ i.isLt]
  have sr (m : ℕ) (f : ℕ → ℤ) : sumRange m f = ∑ i ∈ Finset.range m, f i := by
    induction m with
    | zero => simp [sumRange]
    | succ m ih => rw [sumRange, ih, Finset.sum_range_succ]
  have pm (n : ℕ) (p q : PowerSeries ℤ) :
      chowMul (proj n p) (proj n q) = proj n (p*q) := by
    funext i
    unfold chowMul proj
    rw [sr, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp [coeffOrZero, show j ≤ n by omega, show i.val - j ≤ n by omega]
  have cm {n : ℕ} (a b : ChowPn n) : chowMul a b = chowMul b a := by
    obtain ⟨p,rfl⟩ := sur n a
    obtain ⟨q,rfl⟩ := sur n b
    rw [pm, pm, mul_comm]
  have ca {n : ℕ} (a b c : ChowPn n) :
      chowMul (chowMul a b) c = chowMul a (chowMul b c) := by
    obtain ⟨p,rfl⟩ := sur n a
    obtain ⟨q,rfl⟩ := sur n b
    obtain ⟨r,rfl⟩ := sur n c
    rw [pm, pm, pm, pm, mul_assoc]
  have co {n : ℕ} (a : ChowPn n) : chowMul a (chowOne n) = a := by
    obtain ⟨p,rfl⟩ := sur n a
    have e : chowOne n = proj n 1 := by funext i; exact (PowerSeries.coeff_one _).symm
    rw [e, pm, mul_one]
  have sb (m : ℕ) (f g : ℕ → ℤ) (h : ∀ i, i < m → f i = g i) :
      sumRange m f = sumBelow m (fun i _ => g i) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sumRange, sumBelow, ih (fun i hi => h i (by omega)), h m (by omega)]
  have ci {n : ℕ} (a : ChowPn n) (ha : IsUnitChern a) :
      chowMul a (chowInv n a) = chowOne n := by
    rw [cm]
    funext ⟨k,hk⟩
    change a 0 = 1 at ha
    cases k with
    | zero => simp [chowMul, chowInv, chowInvCoeff, sumRange, coeffOrZero, ha, chowOne]
    | succ k =>
      let g := fun j => coeffOrZero a (k+1-j) * chowInvCoeff n a j
      unfold chowMul
      dsimp only
      rw [sumRange, sb _ _ g (by
        intro j hj
        simp [coeffOrZero, chowInv, g, show j ≤ n by omega, mul_comm])]
      have eg : chowInvCoeff n a (k+1) = -sumBelow (k+1) (fun i _ => g i) := by
        rw [chowInvCoeff]
      simp [coeffOrZero, chowInv, show k+1 ≤ n by omega, ha, chowOne, eg]
  have cancel {n : ℕ} (a b : ChowPn n) (ha : IsUnitChern a) :
      chowMul (chowMul a b) (chowInv n a) = b := by
    rw [cm a b, ca, ci a ha, co]
  have res {n : ℕ} {S : Type} {E : S → S → S → Prop} {L : S → Prop}
      (c : S → ChowPn n) (u : ∀ x, IsUnitChern (c x))
      (w : ∀ x y z, E x y z → c y = chowMul (c x) (c z))
      (x l) (h : HasRes E L x l) : c x = altChern c l := by
    induction h with
    | single =>
      rw [altChern, altChern, show chowInv n (chowOne n) = chowOne n from
        (co _).symm.trans ((cm _ _).trans (ci _ rfl)), co]
    | step _ he _ ih => rw [altChern, ← ih, w _ _ _ he, cancel _ _ (u _)]
  have uniq {n : ℕ} {S : Type} {E : S → S → S → Prop} {L : S → Prop}
      (c d : S → ChowPn n) (u : ∀ x, IsUnitChern (c x)) (v : ∀ x, IsUnitChern (d x))
      (w : ∀ x y z, E x y z → c y = chowMul (c x) (c z))
      (t : ∀ x y z, E x y z → d y = chowMul (d x) (d z))
      (e : ∀ x, L x → c x = d x) (x l) (h : HasRes E L x l) : c x = d x := by
    induction h with
    | single he => exact e _ he
    | @step F K A rest he hex _ ih =>
      rw [← cancel (c K) (c F) (u _), ← w _ _ _ hex, e _ he, ih, t _ _ _ hex, cancel _ _ (v _)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨cm, ca, co, ?_, ?_⟩
    · intro a b ha hb
      change a 0 = 1 at ha
      change b 0 = 1 at hb
      change chowMul a b 0 = 1
      simp [chowMul, sumRange, coeffOrZero, ha, hb]
    · intro c hc
      refine ⟨?_, ci c hc, ?_⟩
      · unfold IsUnitChern chowInv
        change chowInvCoeff n c 0 = 1
        rw [chowInvCoeff]
      · intro d hd
        rw [← cancel c d hc, hd, cm, co]
  · intro n S E L
    exact ⟨res, uniq, fun c u w x l r hl hr => (res c u w x l hl).symm.trans (res c u w x r hr)⟩
  · intro n S E line c u w h
    have lines (d : S → ChowPn n) (t : ∀ x y z, E x y z → d y = chowMul (d x) (d z))
        (e : ∀ i, d (line i) = chowLine n i) (x l) (hl : IsLineSum E line x l) :
        d x = prodLine n l := by
      induction hl with
      | single i => rw [prodLine, prodLine, co, e]
      | cons he _ ih => rw [prodLine, t _ _ _ he, e, ih]
    refine ⟨lines c w h, ?_⟩
    intro d v t e x l hl
    refine uniq c d u v w t ?_ x l hl
    rintro y ⟨ds,hd⟩
    rw [lines c w h y ds hd, lines d t e y ds hd]
  · intro n
    clear res uniq cancel sb pm sur proj
    let a := chowLine n (-1)
    let b := chowLine n (-2)
    let f := chowMul (chowMul a a) (chowInv n b)
    have ef : chowMul b f = chowMul a a := by
      unfold f
      rw [cm, ca, cm (chowInv n b), ci b rfl, co]
    have lc (d : ℤ) (p : ChowPn n) (k : ℕ) (hk : k+1 < n+1) :
        chowMul (chowLine n d) p ⟨k+1,hk⟩ =
        p ⟨k+1,hk⟩ + d * p ⟨k,by omega⟩ := by
      unfold chowMul
      dsimp only
      rw [sr, Finset.sum_range_succ', Finset.sum_eq_single 0]
      · rw [add_comm]
        simp [coeffOrZero, chowLine, show 1 ≤ n by omega, show k ≤ n by omega,
          show k+1 ≤ n by omega]
      · intro j hj ne
        rw [Finset.mem_range] at hj
        simp [coeffOrZero, chowLine, ne, show j+1 ≤ n by omega]
      · simp
    have z : f ⟨0,by omega⟩ = 1 := by
      have h := congrFun ef ⟨0, by omega⟩
      simpa [chowMul, sumRange, coeffOrZero, a, b, chowLine] using h
    change ∀ i : Fin (n+1), (i.val = 0 → f i = 1) ∧ (i.val = 1 → f i = 0) ∧
      (2 ≤ i.val → f i = ((2 ^ (i.val - 2) : ℕ) : ℤ))
    rintro ⟨k,hk⟩
    dsimp only
    induction k with
    | zero => exact ⟨fun _ => z, by omega, by omega⟩
    | succ k ih =>
      have h := congrFun ef ⟨k+1,hk⟩
      change chowMul (chowLine n (-2)) f _ = chowMul (chowLine n (-1)) a _ at h
      rw [lc, lc] at h
      specialize ih (by omega)
      cases k with
      | zero =>
        rw [z] at h
        change f ⟨0+1,hk⟩ + (-2) * 1 = -1 + (-1) * 1 at h
        exact ⟨by omega, fun _ => by linarith only [h], by omega⟩
      | succ k =>
        refine ⟨by omega, by omega, fun _ => ?_⟩
        cases k with
        | zero =>
          rw [ih.2.1 rfl] at h
          norm_num [a, chowLine] at h ⊢
          omega
        | succ k =>
          rw [ih.2.2 (by omega)] at h
          simp [a, chowLine] at h
          simp [pow_succ]
          linarith
