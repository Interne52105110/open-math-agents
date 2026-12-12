import OMAStatements.S_mo_320676
import Mathlib

/-!
`finSumInt` is the usual finite sum. Parts 1 to 3 are linear algebra with the Cartan matrix
`C i k = ⟨α_i, α_k^∨⟩` and the two identities `adj * C = det • 1`, `C * adj = det • 1`, after
swapping double sums. Part 4: the sum of the coordinates of `φ_n(c, m)` is `n m`, and the
coordinate `t` of `∑ c_i α_i` is `c_t - c_{t-1}`; this gives injectivity (by induction on `t`)
and an explicit preimage built from partial sums.
-/

open OMA.S_mo_320676 in
theorem OMA.solution : type_of% @OMA.S_mo_320676.main := by
  have hS : ∀ (k : ℕ) (f : Fin k → ℤ), finSumInt f = ∑ i, f i := by
    intro k
    induction k with
    | zero => intro f; simp [finSumInt]
    | succ k ih => intro f; rw [finSumInt, ih, Fin.sum_univ_castSucc]
  have GA : ∀ {p q : ℕ} (a : Fin p → ℤ) (B : Fin p → Fin q → ℤ) (v : Fin q → ℤ),
      ∑ t, (∑ j, a j * B j t) * v t = ∑ j, a j * ∑ t, B j t * v t := by
    intro p q a B v
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have GB : ∀ {p q : ℕ} (a : Fin p → ℤ) (B : Fin p → Fin q → ℤ) (v : Fin q → ℤ),
      ∑ t, v t * (∑ j, a j * B j t) = ∑ j, a j * ∑ t, v t * B j t := by
    intro p q a B v
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hAC : ∀ (n r : ℕ) (D : SplitRootDatum n r) (j k : Fin r),
      ∑ i, D.adj j i * (∑ t, D.root i t * D.coroot k t) = if j = k then D.detC else 0 := by
    intro n r D j k
    have := D.adj_mul_cartan j k
    simp only [dot, hS] at this
    exact this
  have hCA : ∀ (n r : ℕ) (D : SplitRootDatum n r) (i l : Fin r),
      ∑ j, (∑ t, D.root i t * D.coroot j t) * D.adj j l = if i = l then D.detC else 0 := by
    intro n r D i l
    have := D.cartan_mul_adj i l
    simp only [dot, hS] at this
    exact this
  have L : ∀ (n r : ℕ) (D : SplitRootDatum n r) (c : Fin r → ℤ) (l : Fin r),
      ∑ k, (∑ i, c i * (∑ t, D.root i t * D.coroot k t)) * D.adj k l = c l * D.detC := by
    intro n r D c l
    rw [GA]
    simp [hCA]
  have L2 : ∀ (n r : ℕ) (D : SplitRootDatum n r) (a : Fin r → ℤ) (k : Fin r),
      ∑ i, (∑ j, a j * D.adj j i) * (∑ t, D.root i t * D.coroot k t) = a k * D.detC := by
    intro n r D a k
    rw [GA]
    simp [hAC]
  have L3 : ∀ (n r : ℕ) (D : SplitRootDatum n r) (c : Fin r → ℤ) (l : Fin r),
      ∑ i, D.adj l i * (∑ j, c j * (∑ t, D.root i t * D.coroot j t)) = c l * D.detC := by
    intro n r D c l
    rw [GB]
    simp [hAC]
  have L4 : ∀ (n r : ℕ) (D : SplitRootDatum n r) (y : Fin r → ℤ) (i : Fin r),
      ∑ j, (∑ l, D.adj j l * y l) * (∑ t, D.root i t * D.coroot j t) = y i * D.detC := by
    intro n r D y i
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ l, ∑ j, D.adj j l * y l * (∑ t, D.root i t * D.coroot j t)
        = y l * (if i = l then D.detC else 0) := by
      intro l
      rw [← hCA n r D i l, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl (fun l _ => e l)]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro n r D
    have Pair : ∀ (c : Fin r → ℤ) (χ v : Fin n → ℤ), dot (isogenyCharMap D c χ) v
        = ∑ j, c j * (∑ t, D.root j t * v t) + ∑ t, χ t * v t := by
      intro c χ v
      simp only [dot, isogenyCharMap, vecAdd, linComb, hS]
      rw [← GA c D.root v, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have h5 : ∀ i j : Fin r, dot (stdBasis i) (adCoroot D j) = dot (D.root i) (D.coroot j) := by
      intro i j
      simp [dot, hS, stdBasis, adCoroot]
    refine ⟨?_, ⟨Int.natAbs_pos.mpr D.detC_ne_zero, ?_⟩, ?_, fun j => rfl, h5,
      fun i => (h5 i i).trans (D.pairing_diag i), ?_⟩
    · intro c1 c2 χ1 χ2 h1 h2 h
      have hq : ∀ k, ∑ i, c1 i * (∑ t, D.root i t * D.coroot k t)
          = ∑ i, c2 i * (∑ t, D.root i t * D.coroot k t) := by
        intro k
        have e := congrArg (fun w => dot w (D.coroot k)) h
        simp only [Pair] at e
        have z1 := h1 k
        have z2 := h2 k
        simp only [dot, hS] at z1 z2
        linarith
      have hc : c1 = c2 := by
        funext l
        have e1 := L n r D c1 l
        have e2 := L n r D c2 l
        simp only [hq] at e1
        exact mul_right_cancel₀ D.detC_ne_zero (e1.symm.trans e2)
      subst hc
      refine ⟨rfl, ?_⟩
      funext t
      have := congrFun h t
      simp only [isogenyCharMap, vecAdd] at this
      linarith
    · intro w
      obtain ⟨s, hs⟩ : ∃ s : ℤ, Int.ofNat D.detC.natAbs = s * D.detC :=
        ⟨D.detC.sign, by rw [Int.ofNat_eq_natCast, Int.sign_mul_self]⟩
      refine ⟨fun i => s * ∑ j, (∑ t, w t * D.coroot j t) * D.adj j i,
        fun t => s * D.detC * w t
          - ∑ i, (s * ∑ j, (∑ t, w t * D.coroot j t) * D.adj j i) * D.root i t, ?_, ?_⟩
      · intro k
        simp only [dot, hS]
        calc _ = ∑ t, (s * D.detC * (w t * D.coroot k t)
                - (∑ i, (s * ∑ j, (∑ t, w t * D.coroot j t) * D.adj j i) * D.root i t)
                  * D.coroot k t) := Finset.sum_congr rfl (fun _ _ => by ring)
          _ = s * D.detC * ∑ t, w t * D.coroot k t
              - ∑ i, (s * ∑ j, (∑ t, w t * D.coroot j t) * D.adj j i)
                * ∑ t, D.root i t * D.coroot k t := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, GA]
          _ = 0 := by
            simp only [mul_assoc, ← Finset.mul_sum, L2]
            ring
      · funext t
        simp only [vecScale, isogenyCharMap, vecAdd, linComb, hS]
        rw [hs]
        ring
    · intro i
      funext t
      simp [isogenyCharMap, vecAdd, linComb, hS, stdBasis, zeroVec]
    · intro c v
      rw [Pair]
      simp [dot, hS, isogenyAdCocharMap, zeroVec]
  · -- Part 2
    intro n r D
    have PairD : ∀ (c : Fin r → ℤ) (μ u : Fin n → ℤ), dot u (dualIsogenyCocharMap D c μ)
        = ∑ j, c j * (∑ t, u t * D.coroot j t) + ∑ t, u t * μ t := by
      intro c μ u
      simp only [dot, dualIsogenyCocharMap, vecAdd, linComb, hS]
      rw [← GB c D.coroot u, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    refine ⟨?_, ?_⟩
    · intro c1 c2 μ1 μ2 h1 h2 h
      have hq : ∀ i, ∑ j, c1 j * (∑ t, D.root i t * D.coroot j t)
          = ∑ j, c2 j * (∑ t, D.root i t * D.coroot j t) := by
        intro i
        have e := congrArg (fun w => dot (D.root i) w) h
        simp only [PairD] at e
        have z1 := h1 i
        have z2 := h2 i
        simp only [dot, hS] at z1 z2
        linarith
      have hc : c1 = c2 := by
        funext l
        have e1 := L3 n r D c1 l
        have e2 := L3 n r D c2 l
        simp only [hq] at e1
        exact mul_right_cancel₀ D.detC_ne_zero (e1.symm.trans e2)
      subst hc
      refine ⟨rfl, ?_⟩
      funext t
      have := congrFun h t
      simp only [dualIsogenyCocharMap, vecAdd] at this
      linarith
    · intro v
      obtain ⟨s, hs⟩ : ∃ s : ℤ, Int.ofNat D.detC.natAbs = s * D.detC :=
        ⟨D.detC.sign, by rw [Int.ofNat_eq_natCast, Int.sign_mul_self]⟩
      refine ⟨fun j => s * ∑ l, D.adj j l * (∑ t, D.root l t * v t),
        fun t => s * D.detC * v t
          - ∑ j, (s * ∑ l, D.adj j l * (∑ t, D.root l t * v t)) * D.coroot j t, ?_, ?_⟩
      · intro i
        simp only [dot, hS]
        calc _ = ∑ t, (s * D.detC * (D.root i t * v t)
                - D.root i t * (∑ j, (s * ∑ l, D.adj j l * (∑ t, D.root l t * v t))
                  * D.coroot j t)) := Finset.sum_congr rfl (fun _ _ => by ring)
          _ = s * D.detC * ∑ t, D.root i t * v t
              - ∑ j, (s * ∑ l, D.adj j l * (∑ t, D.root l t * v t))
                * ∑ t, D.root i t * D.coroot j t := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, GB]
          _ = 0 := by
            simp only [mul_assoc, ← Finset.mul_sum, L4]
            ring
      · funext t
        simp only [vecScale, dualIsogenyCocharMap, vecAdd, linComb, hS]
        rw [hs]
        ring
  · -- Part 3
    intro n r D
    refine ⟨?_, ?_, ?_⟩
    · intro w k
      simp only [dot, centerPowerProj, vecSub, vecScale, linComb, hS]
      have e : ∀ a : Fin r → ℤ,
          ∑ t, (D.detC * w t - ∑ i, (∑ j, a j * D.adj j i) * D.root i t) * D.coroot k t
            = D.detC * ∑ t, w t * D.coroot k t - a k * D.detC := by
        intro a
        calc _ = ∑ t, (D.detC * (w t * D.coroot k t)
                - (∑ i, (∑ j, a j * D.adj j i) * D.root i t) * D.coroot k t) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
          _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, GA, L2]
      rw [e]
      ring
    · intro c
      have hc' : ∀ i, ∑ j, (∑ t, (∑ l, c l * D.root l t) * D.coroot j t) * D.adj j i
          = c i * D.detC := by
        intro i
        calc _ = ∑ j, (∑ l, c l * ∑ t, D.root l t * D.coroot j t) * D.adj j i :=
              Finset.sum_congr rfl (fun j _ => by rw [GA])
          _ = _ := L n r D c i
      funext t
      simp only [centerPowerProj, vecSub, vecScale, linComb, dot, hS, zeroVec, hc']
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero (fun _ _ => by ring)
    · intro w μ hμ
      have hμ' : ∀ i, ∑ t, D.root i t * μ t = 0 := by
        intro i
        have := hμ i
        simp only [dot, hS] at this
        exact this
      simp only [centerPowerProj, vecSub, vecScale, linComb, dot, hS]
      have e : ∀ a : Fin r → ℤ,
          ∑ t, (D.detC * w t - ∑ i, a i * D.root i t) * μ t = D.detC * ∑ t, w t * μ t := by
        intro a
        have e2 : ∑ t, (∑ i, a i * D.root i t) * μ t = 0 := by
          rw [GA]
          simp [hμ']
        calc _ = ∑ t, (D.detC * (w t * μ t) - (∑ i, a i * D.root i t) * μ t) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
          _ = D.detC * ∑ t, w t * μ t := by
            rw [Finset.sum_sub_distrib, e2, Finset.mul_sum, sub_zero]
      exact e _
  · -- Part 4
    intro n hn
    obtain ⟨cc, hcc1, hcc0⟩ : ∃ cc : (Fin (n - 1) → ℤ) → ℕ → ℤ,
        (∀ c (i : Fin (n - 1)), cc c i.val = c i) ∧ (∀ c i, n - 1 ≤ i → cc c i = 0) :=
      ⟨fun c i => if h : i < n - 1 then c ⟨i, h⟩ else 0, fun c i => dif_pos i.isLt,
        fun c i hi => dif_neg (by omega)⟩
    have e1 : ∀ (c : Fin (n - 1) → ℤ) (t : Fin n),
        ∑ i : Fin (n - 1), (if t.val = i.val then c i else 0) = cc c t.val := by
      intro c t
      by_cases h : t.val < n - 1
      · rw [Finset.sum_eq_single ⟨t.val, h⟩
          (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm)))
          (fun hn' => absurd (Finset.mem_univ _) hn'), if_pos rfl]
        exact (hcc1 c ⟨t.val, h⟩).symm
      · rw [hcc0 c _ (by omega)]
        exact Finset.sum_eq_zero (fun i _ => if_neg (by have := i.isLt; omega))
    have e2 : ∀ (c : Fin (n - 1) → ℤ) (t : Fin n),
        ∑ i : Fin (n - 1), (if t.val = i.val + 1 then c i else 0)
          = if 1 ≤ t.val then cc c (t.val - 1) else 0 := by
      intro c t
      by_cases h : 1 ≤ t.val
      · have h2 : t.val - 1 < n - 1 := by have := t.isLt; omega
        rw [Finset.sum_eq_single ⟨t.val - 1, h2⟩
          (fun b _ hb => if_neg (fun e => hb (Fin.ext (by show b.val = t.val - 1; omega))))
          (fun hn' => absurd (Finset.mem_univ _) hn'),
          if_pos (by show t.val = t.val - 1 + 1; omega), if_pos h]
        exact (hcc1 c ⟨t.val - 1, h2⟩).symm
      · rw [if_neg h]
        exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))
    have F : ∀ (c : Fin (n - 1) → ℤ) (t : Fin n), ∑ i, c i * glnRoot n i t
        = cc c t.val - (if 1 ≤ t.val then cc c (t.val - 1) else 0) := by
      intro c t
      rw [← e1, ← e2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [glnRoot]
      split_ifs <;> omega
    have Z : ∀ i : Fin (n - 1), ∑ t : Fin n, glnRoot n i t = 0 := by
      intro i
      have hi := i.isLt
      have e : ∀ t : Fin n, glnRoot n i t = (if t = ⟨i.val, by omega⟩ then 1 else 0)
          - (if t = ⟨i.val + 1, by omega⟩ then 1 else 0) := by
        intro t
        simp only [glnRoot, Fin.ext_iff]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_self]
    have hφ : ∀ (c : Fin (n - 1) → ℤ) (m : ℤ) (t : Fin n),
        glnIsogenyCharMap n c m t = (∑ i, c i * glnRoot n i t) + m := by
      intro c m t
      simp only [glnIsogenyCharMap, vecAdd, linComb, vecScale, glnDet, hS, mul_one]
    have TS : ∀ (c : Fin (n - 1) → ℤ) (m : ℤ), ∑ t, glnIsogenyCharMap n c m t = n * m := by
      intro c m
      rw [Finset.sum_congr rfl (fun t _ => hφ c m t), Finset.sum_add_distrib, Finset.sum_comm]
      simp [← Finset.mul_sum, Z]
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have CH : ∀ w : Fin n → ℤ, (∃ c m, w = glnIsogenyCharMap n c m) ↔
        (∃ q : ℤ, finSumInt w = Int.ofNat n * q) := by
      intro w
      constructor
      · rintro ⟨c, m, rfl⟩
        exact ⟨m, by rw [hS, TS, Int.ofNat_eq_natCast]⟩
      · rintro ⟨q, hq⟩
        rw [hS, Int.ofNat_eq_natCast] at hq
        have PS0 : ∑ t : Fin n, (if t.val ≤ 0 then w t else 0) = w ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩
            (fun b _ hb => if_neg (fun e => hb (Fin.ext (by show b.val = 0; omega))))
            (fun hn' => absurd (Finset.mem_univ _) hn'), if_pos (Nat.le_refl 0)]
        have PSs : ∀ k (hk : k + 1 < n), ∑ t : Fin n, (if t.val ≤ k + 1 then w t else 0)
            = (∑ t : Fin n, if t.val ≤ k then w t else 0) + w ⟨k + 1, hk⟩ := by
          intro k hk
          have e : ∀ t : Fin n, (if t.val ≤ k + 1 then w t else 0)
              = (if t.val ≤ k then w t else 0) + (if t.val = k + 1 then w t else 0) := by
            intro t
            split_ifs <;> omega
          have single : ∑ t : Fin n, (if t.val = k + 1 then w t else 0) = w ⟨k + 1, hk⟩ := by
            rw [Finset.sum_eq_single ⟨k + 1, hk⟩
              (fun b _ hb => if_neg (fun e => hb (Fin.ext e)))
              (fun hn' => absurd (Finset.mem_univ _) hn'), if_pos rfl]
          rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_add_distrib, single]
        have PStop : ∑ t : Fin n, (if t.val ≤ n - 1 then w t else 0) = ∑ t, w t :=
          Finset.sum_congr rfl (fun t _ => if_pos (by have := t.isLt; omega))
        obtain ⟨c, hc⟩ : ∃ c : Fin (n - 1) → ℤ, ∀ i, c i
            = (∑ t : Fin n, if t.val ≤ i.val then w t else 0) - ((i.val : ℤ) + 1) * q :=
          ⟨_, fun _ => rfl⟩
        have hct : ∀ k (hk : k < n - 1), cc c k
            = (∑ t : Fin n, if t.val ≤ k then w t else 0) - ((k : ℤ) + 1) * q :=
          fun k hk => (hcc1 c ⟨k, hk⟩).trans (hc ⟨k, hk⟩)
        refine ⟨c, q, ?_⟩
        funext t
        rw [hφ, F]
        rcases Nat.eq_zero_or_pos t.val with h0 | hpos
        · have hw : w t = w ⟨0, by omega⟩ := congrArg w (Fin.ext h0)
          rw [h0, if_neg (by decide : ¬ (1 ≤ 0)), hct 0 (by omega), PS0, hw, Nat.cast_zero]
          ring
        · obtain ⟨k, hk⟩ : ∃ k, t.val = k + 1 := ⟨t.val - 1, by omega⟩
          have htn := t.isLt
          have hw : w t = w ⟨k + 1, by omega⟩ := congrArg w (Fin.ext hk)
          by_cases hk2 : k + 1 < n - 1
          · rw [hk, if_pos (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, hct (k + 1) hk2,
              hct k (by omega), PSs k (by omega), hw]
            push_cast
            ring
          · have hkn : k + 1 = n - 1 := by omega
            rw [hk, if_pos (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, hcc0 c (k + 1) (by omega),
              hct k (by omega), hw]
            have f1 := PSs k (by omega)
            have f2 : ∑ t : Fin n, (if t.val ≤ k + 1 then w t else 0) = ∑ t, w t := by
              rw [hkn]
              exact PStop
            have hnk : (n : ℤ) = (k : ℤ) + 2 := by omega
            rw [hnk] at hq
            linarith
    refine ⟨?_, CH, ?_, ?_, ?_⟩
    · intro c1 c2 m1 m2 h
      have hm : m1 = m2 := by
        have e := congrArg (fun w => ∑ t, w t) h
        simp only [TS] at e
        exact mul_left_cancel₀ hn0 e
      subst hm
      have G : ∀ t : Fin n, cc c1 t.val - (if 1 ≤ t.val then cc c1 (t.val - 1) else 0)
          = cc c2 t.val - (if 1 ≤ t.val then cc c2 (t.val - 1) else 0) := by
        intro t
        have e := congrFun h t
        rw [← F, ← F]
        rw [hφ, hφ] at e
        linarith
      have G' : ∀ k (hk : k < n), cc c1 k - (if 1 ≤ k then cc c1 (k - 1) else 0)
          = cc c2 k - (if 1 ≤ k then cc c2 (k - 1) else 0) := fun k hk => G ⟨k, hk⟩
      have P : ∀ k, cc c1 k = cc c2 k := by
        intro k
        induction k with
        | zero =>
          have e := G' 0 (by omega)
          rw [if_neg (by decide : ¬ (1 ≤ 0)), if_neg (by decide : ¬ (1 ≤ 0))] at e
          linarith
        | succ k ih =>
          by_cases hk : k + 1 < n
          · have e := G' (k + 1) hk
            rw [if_pos (by omega : 1 ≤ k + 1), if_pos (by omega : 1 ≤ k + 1),
              Nat.add_sub_cancel] at e
            linarith
          · rw [hcc0 c1 _ (by omega), hcc0 c2 _ (by omega)]
      refine ⟨funext fun i => ?_, rfl⟩
      rw [← hcc1 c1 i, ← hcc1 c2 i]
      exact P i.val
    · intro w
      obtain ⟨c, m, h⟩ := (CH (vecScale (Int.ofNat n) w)).mpr
        ⟨finSumInt w, by simp only [hS, vecScale, Finset.mul_sum]⟩
      exact ⟨c, m, h⟩
    · rintro ⟨c, m, h⟩
      obtain ⟨q, hq⟩ := (CH _).mp ⟨c, m, h⟩
      have h1 : ∀ i : Fin n, finSumInt (stdBasis i) = 1 := by
        intro i
        rw [hS]
        simp [stdBasis]
      rw [h1, Int.ofNat_eq_natCast] at hq
      have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
      rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
    · simp [dot, glnDet, hS]
