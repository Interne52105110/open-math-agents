import OMAStatements.S_mo_207662
import Mathlib

/-!
Write `S = ∑ m_i`, `Q = ∑ m_i ^ 2`, so that `-K · β = 3 n + S` and `β ^ 2 = n ^ 2 - Q`.
* Cauchy-Schwarz in the form `∑ (k m_i - S) ^ 2 = k (k Q - S ^ 2)` gives the Hodge index
  inequality, the quadratic degree bound, and the equality cases (all `m_i` equal).
* Parity: `m (m + 1)` is even, which gives adjunction.
* For `(-1)`-curves of degree `0, 1, 2` the sum `∑ m_i (m_i ± 1)` vanishes termwise.
* For `k = 0, 1, 2` the effective cone is a free monoid in suitable coordinates and
  every generator has weight one, every effective class weight at least one.
* The decompositions of `-K` for `k = 3, 6, 7` are explicit.
-/

open OMA.S_mo_207662 in
theorem OMA.solution : type_of% @OMA.S_mo_207662.main := by
  have step : ∀ (k : ℕ) (f : Fin (k + 1) → ℤ), finIntSum (k + 1) f =
      finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k, Nat.lt_succ_self k⟩ :=
    fun _ _ => rfl
  have Sadd : ∀ (k : ℕ) (f g : Fin k → ℤ),
      finIntSum k (fun i => f i + g i) = finIntSum k f + finIntSum k g := by
    intro k
    induction k with
    | zero =>
      intro f g
      rfl
    | succ k ih =>
      intro f g
      rw [step, step, step, ih]
      ring
  have Smul : ∀ (k : ℕ) (c : ℤ) (f : Fin k → ℤ),
      finIntSum k (fun i => c * f i) = c * finIntSum k f := by
    intro k
    induction k with
    | zero =>
      intro c f
      show (0 : ℤ) = c * 0
      rw [mul_zero]
    | succ k ih =>
      intro c f
      rw [step, step, ih]
      ring
  have Sconst : ∀ (k : ℕ) (c : ℤ), finIntSum k (fun _ => c) = (k : ℤ) * c := by
    intro k
    induction k with
    | zero =>
      intro c
      show (0 : ℤ) = ((0 : ℕ) : ℤ) * c
      rw [Nat.cast_zero, zero_mul]
    | succ k ih =>
      intro c
      rw [step, ih, Nat.cast_succ]
      ring
  have Snonneg : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ i, 0 ≤ f i) → 0 ≤ finIntSum k f := by
    intro k
    induction k with
    | zero =>
      intro f _
      exact le_refl 0
    | succ k ih =>
      intro f hf
      rw [step]
      exact add_nonneg (ih _ fun i => hf _) (hf _)
  have Szero : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ i, 0 ≤ f i) → finIntSum k f = 0 →
      ∀ i, f i = 0 := by
    intro k
    induction k with
    | zero =>
      intro f _ _ i
      exact i.elim0
    | succ k ih =>
      intro f hf h i
      rw [step] at h
      have h1 := Snonneg k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _)
      have h2 := hf ⟨k, Nat.lt_succ_self k⟩
      have h3 : finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 0 := by omega
      have h4 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      by_cases hi : i.1 = k
      · have e : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        rw [e]
        exact h4
      · have hlt : i.1 < k := by
          have := i.2
          omega
        exact ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun j => hf _) h3 ⟨i.1, hlt⟩
  have Seven : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ i, (2 : ℤ) ∣ f i) → (2 : ℤ) ∣ finIntSum k f := by
    intro k
    induction k with
    | zero =>
      intro f _
      exact dvd_zero 2
    | succ k ih =>
      intro f hf
      rw [step]
      exact dvd_add (ih _ fun i => hf _) (hf _)
  have uniq : ∀ (k : ℕ) (f : Fin k → ℤ), (∀ i, 0 ≤ f i) → finIntSum k f = 1 →
      ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
    intro k
    induction k with
    | zero =>
      intro f _ h
      have h' : (0 : ℤ) = 1 := h
      omega
    | succ k ih =>
      intro f hf h
      rw [step] at h
      have h1 := Snonneg k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _)
      have h2 := hf ⟨k, Nat.lt_succ_self k⟩
      by_cases hl : f ⟨k, Nat.lt_succ_self k⟩ = 0
      · have h3 : finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 1 := by omega
        obtain ⟨i, hi1, hi0⟩ :=
          ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _) h3
        refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi1, fun j hj => ?_⟩
        by_cases hjk : j.1 = k
        · have e : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
          rw [e]
          exact hl
        · have hjlt : j.1 < k := by
            have := j.2
            omega
          exact hi0 ⟨j.1, hjlt⟩ (fun e => hj (Fin.ext (show j.1 = i.1 from congrArg Fin.val e)))
      · have h3 : finIntSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 0 := by omega
        have h4 : f ⟨k, Nat.lt_succ_self k⟩ = 1 := by omega
        have hz := Szero k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _) h3
        refine ⟨⟨k, Nat.lt_succ_self k⟩, h4, fun j hj => ?_⟩
        have hjlt : j.1 < k := by
          have := j.2
          have hne : j.1 ≠ k := fun e => hj (Fin.ext e)
          omega
        exact hz ⟨j.1, hjlt⟩
  have CSid : ∀ (k : ℕ) (f : Fin k → ℤ),
      finIntSum k (fun i => ((k : ℤ) * f i - finIntSum k f) * ((k : ℤ) * f i - finIntSum k f))
        = (k : ℤ) * ((k : ℤ) * finIntSum k (fun i => f i * f i)
            - finIntSum k f * finIntSum k f) := by
    intro k f
    have fe : (fun i : Fin k =>
        ((k : ℤ) * f i - finIntSum k f) * ((k : ℤ) * f i - finIntSum k f)) =
        fun i => (k : ℤ) * (k : ℤ) * (f i * f i) +
          ((-2 * (k : ℤ) * finIntSum k f) * f i + finIntSum k f * finIntSum k f) := by
      funext i
      ring
    rw [fe, Sadd, Smul, Sadd, Smul, Sconst]
    ring
  have CSnn : ∀ (k : ℕ) (f : Fin k → ℤ),
      0 ≤ (k : ℤ) * ((k : ℤ) * finIntSum k (fun i => f i * f i)
            - finIntSum k f * finIntSum k f) := by
    intro k f
    rw [← CSid k f]
    exact Snonneg k _ (fun i => mul_self_nonneg _)
  have CS' : ∀ (k : ℕ) (f : Fin k → ℤ),
      finIntSum k f * finIntSum k f ≤ (k : ℤ) * finIntSum k (fun i => f i * f i) := by
    intro k f
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [finIntSum]
    · have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (CSnn k f) hk')
  have CSeq : ∀ (k : ℕ) (f : Fin k → ℤ),
      (k : ℤ) * ((k : ℤ) * finIntSum k (fun i => f i * f i)
            - finIntSum k f * finIntSum k f) = 0 → ∀ i, (k : ℤ) * f i = finIntSum k f := by
    intro k f h i
    have hz := Szero k
      (fun j => ((k : ℤ) * f j - finIntSum k f) * ((k : ℤ) * f j - finIntSum k f))
      (fun j => mul_self_nonneg _) ((CSid k f).trans h) i
    have h0 := mul_self_eq_zero.mp hz
    linarith
  have hac : ∀ (k : ℕ) (β : DPClass k), acDeg β = 3 * β.n + finIntSum k β.m := by
    intro k β
    show 3 * β.n - finIntSum k (fun i => -1 * β.m i) = 3 * β.n + finIntSum k β.m
    rw [Smul]
    ring
  have mkeq : ∀ (k : ℕ) (β γ : DPClass k), β.n = γ.n → β.m = γ.m → β = γ := by
    rintro k ⟨n, m⟩ ⟨n', m'⟩ h h'
    have h1 : n = n' := h
    have h2 : m = m' := h'
    rw [h1, h2]
  -- Part 1
  have p1a : ∀ k : ℕ, dpDot (antiCan k) (antiCan k) = 9 - (k : ℤ) := by
    intro k
    show (3 : ℤ) * 3 - finIntSum k (fun _ => (-1 : ℤ) * -1) = 9 - (k : ℤ)
    rw [Sconst]
    ring
  have par : ∀ (k : ℕ) (β : DPClass k), (2 : ℤ) ∣ (dpDot β β - acDeg β) := by
    intro k β
    rw [hac]
    have h1 : (2 : ℤ) ∣ β.n * (β.n + 1) := even_iff_two_dvd.mp (Int.even_mul_succ_self β.n)
    have h2 : (2 : ℤ) ∣ finIntSum k (fun i => β.m i * (β.m i + 1)) :=
      Seven k _ (fun i => even_iff_two_dvd.mp (Int.even_mul_succ_self (β.m i)))
    have fe : (fun i : Fin k => β.m i * (β.m i + 1)) = fun i => β.m i * β.m i + β.m i := by
      funext i
      ring
    rw [fe, Sadd] at h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨a - 2 * β.n - b, ?_⟩
    show β.n * β.n - finIntSum k (fun i => β.m i * β.m i) - (3 * β.n + finIntSum k β.m)
      = 2 * (a - 2 * β.n - b)
    linear_combination ha - hb
  have indec : ∀ (k : ℕ) (Eff : DPClass k → Prop) (β : DPClass k),
      (∀ γ, Eff γ → 1 ≤ acDeg γ) → Eff β → acDeg β = 1 → IsIndecomposable Eff β := by
    intro k Eff β hpos hβ h1
    refine ⟨hβ, fun β₁ β₂ e₁ e₂ he => ?_⟩
    have a1 := hpos β₁ e₁
    have a2 := hpos β₂ e₂
    have hs : acDeg (dpAdd β₁ β₂) = acDeg β₁ + acDeg β₂ := by
      rw [hac, hac, hac]
      show 3 * (β₁.n + β₂.n) + finIntSum k (fun i => β₁.m i + β₂.m i) = _
      rw [Sadd]
      ring
    rw [he, h1] at hs
    omega
  have hodge : ∀ (k : ℕ), k ≤ 8 → ∀ β : DPClass k,
      (9 - (k : ℤ)) * dpDot β β ≤ acDeg β * acDeg β := by
    intro k hk β
    rw [hac]
    have hQ := Snonneg k (fun i => β.m i * β.m i) (fun i => mul_self_nonneg _)
    have hcs := CS' k β.m
    have hk' : (k : ℤ) ≤ 8 := by exact_mod_cast hk
    show (9 - (k : ℤ)) * (β.n * β.n - finIntSum k (fun i => β.m i * β.m i)) ≤ _
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hkz : (k : ℤ) = 0 := by exact_mod_cast h0
      rw [hkz] at hcs ⊢
      have hS : finIntSum k β.m = 0 :=
        mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _))
      rw [hS]
      nlinarith
    · have hk0 : (0 : ℤ) < k := by exact_mod_cast hpos
      refine le_of_mul_le_mul_left ?_ hk0
      nlinarith [mul_self_nonneg ((k : ℤ) * β.n + 3 * finIntSum k β.m),
        mul_nonneg (show (0 : ℤ) ≤ 9 - k by linarith) (sub_nonneg.mpr hcs)]
  have p1e : ∀ (k : ℕ), k ≤ 7 → ∀ β : DPClass k,
      acDeg β = 1 → -1 ≤ dpDot β β → IsExceptional β := by
    intro k hk β h1 hd
    have hH := hodge k (by omega) β
    rw [h1] at hH
    have hp := par k β
    rw [h1] at hp
    have hk' : (k : ℤ) ≤ 7 := by exact_mod_cast hk
    have hle : dpDot β β ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 7 - k by linarith)
        (show (0 : ℤ) ≤ dpDot β β - 1 by linarith)]
    exact ⟨by omega, h1⟩
  have f8 : ∀ β : DPClass 8,
      acDeg β = 1 → -1 ≤ dpDot β β → IsExceptional β ∨ β = antiCan 8 := by
    intro β h1 hd
    have hH := hodge 8 (le_refl 8) β
    rw [h1] at hH
    have hp := par 8 β
    rw [h1] at hp
    by_cases hd1 : dpDot β β = -1
    · exact Or.inl ⟨hd1, h1⟩
    · right
      have hd2 : dpDot β β = 1 := by omega
      have ha := hac 8 β
      rw [h1] at ha
      have hq : β.n * β.n - finIntSum 8 (fun i => β.m i * β.m i) = 1 := hd2
      have hS : finIntSum 8 β.m = 1 - 3 * β.n := by linarith
      have hQ : finIntSum 8 (fun i => β.m i * β.m i) = β.n * β.n - 1 := by linarith
      have hcs := CS' 8 β.m
      rw [hS, hQ] at hcs
      simp only [Nat.cast_ofNat] at hcs
      have hsq : (β.n - 3) * (β.n - 3) ≤ 0 := by linarith
      have h3 := mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))
      have hn : β.n = 3 := by linarith
      have hm : ∀ i, β.m i = -1 := by
        intro i
        have h := CSeq 8 β.m (by rw [hS, hQ, hn]; norm_num) i
        rw [hS, hn] at h
        omega
      exact mkeq 8 β (antiCan 8) hn (funext hm)
  have P1 : Part1 := ⟨p1a, par, indec, hodge, p1e, f8⟩
  -- Part 2, k = 0
  have ext0 : ∀ β γ : DPClass 0, β.n = γ.n → β = γ :=
    fun β γ h => mkeq 0 β γ h (funext fun i => i.elim0)
  have p2a : ∀ β : DPClass 0, IsIndecomposable Eff0 β ↔ β = dpLine 0 := by
    intro β
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 1 ≤ β.n := h1
      apply ext0
      show β.n = 1
      by_contra hne
      exact h2 ⟨1, β.m⟩ ⟨β.n - 1, β.m⟩ (show (1 : ℤ) ≤ 1 from le_refl 1)
        (show 1 ≤ β.n - 1 by omega) (ext0 _ _ (show 1 + (β.n - 1) = β.n by ring))
    · intro h
      rw [h]
      refine ⟨le_refl (1 : ℤ), fun β₁ β₂ e₁ e₂ he => ?_⟩
      have a : 1 ≤ β₁.n := e₁
      have b : 1 ≤ β₂.n := e₂
      have c : β₁.n + β₂.n = 1 := congrArg DPClass.n he
      omega
  -- Part 2, k = 1
  have ext1 : ∀ β γ : DPClass 1, β.n = γ.n →
      β.m ⟨0, Nat.zero_lt_one⟩ = γ.m ⟨0, Nat.zero_lt_one⟩ → β = γ := by
    intro β γ h h'
    refine mkeq 1 β γ h (funext fun i => ?_)
    have e : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [e]
    exact h'
  have eff1iff : ∀ β : DPClass 1, Eff1 β ↔
      (0 ≤ β.n ∧ 0 ≤ β.n + β.m ⟨0, Nat.zero_lt_one⟩ ∧
        1 ≤ β.n + (β.n + β.m ⟨0, Nat.zero_lt_one⟩)) := by
    intro β
    constructor
    · rintro ⟨hz, hx, hy⟩
      refine ⟨hx, hy, ?_⟩
      by_contra hc
      exact hz (ext1 _ _ (show β.n = 0 by omega)
        (show β.m ⟨0, Nat.zero_lt_one⟩ = 0 by omega))
    · rintro ⟨hx, hy, hs⟩
      refine ⟨fun h => ?_, hx, hy⟩
      have e1 : β.n = 0 := congrArg DPClass.n h
      have e2 : β.m ⟨0, Nat.zero_lt_one⟩ = 0 :=
        congrArg (fun γ : DPClass 1 => γ.m ⟨0, Nat.zero_lt_one⟩) h
      omega
  have split1 : ∀ (G β : DPClass 1), Eff1 G → 0 ≤ β.n - G.n →
      0 ≤ (β.n - G.n) + (β.m ⟨0, Nat.zero_lt_one⟩ - G.m ⟨0, Nat.zero_lt_one⟩) →
      1 ≤ (β.n - G.n) +
        ((β.n - G.n) + (β.m ⟨0, Nat.zero_lt_one⟩ - G.m ⟨0, Nat.zero_lt_one⟩)) →
      (∀ β₁ β₂ : DPClass 1, Eff1 β₁ → Eff1 β₂ → dpAdd β₁ β₂ ≠ β) → False := by
    intro G β hG h1 h2 h3 hdec
    exact hdec G ⟨β.n - G.n, fun i => β.m i - G.m i⟩ hG ((eff1iff _).mpr ⟨h1, h2, h3⟩)
      (ext1 _ _ (show G.n + (β.n - G.n) = β.n by ring)
        (show G.m ⟨0, Nat.zero_lt_one⟩ +
          (β.m ⟨0, Nat.zero_lt_one⟩ - G.m ⟨0, Nat.zero_lt_one⟩) =
          β.m ⟨0, Nat.zero_lt_one⟩ by ring))
  have effE1 : Eff1 (dpExcep ⟨0, Nat.zero_lt_one⟩) :=
    (eff1iff _).mpr ⟨by decide, by decide, by decide⟩
  have effS1 : Eff1 dpSubExcep1 := (eff1iff _).mpr ⟨by decide, by decide, by decide⟩
  have wt1 : ∀ β₁ β₂ : DPClass 1, Eff1 β₁ → Eff1 β₂ →
      2 ≤ (dpAdd β₁ β₂).n + ((dpAdd β₁ β₂).n + (dpAdd β₁ β₂).m ⟨0, Nat.zero_lt_one⟩) := by
    intro β₁ β₂ e₁ e₂
    obtain ⟨a1, a2, a3⟩ := (eff1iff _).mp e₁
    obtain ⟨b1, b2, b3⟩ := (eff1iff _).mp e₂
    show 2 ≤ (β₁.n + β₂.n) + ((β₁.n + β₂.n) +
      (β₁.m ⟨0, Nat.zero_lt_one⟩ + β₂.m ⟨0, Nat.zero_lt_one⟩))
    omega
  have p2b : ∀ β : DPClass 1, IsIndecomposable Eff1 β ↔
      β = dpExcep ⟨0, Nat.zero_lt_one⟩ ∨ β = dpSubExcep1 := by
    intro β
    constructor
    · rintro ⟨heff, hdec⟩
      obtain ⟨hx, hy, hs⟩ := (eff1iff _).mp heff
      by_contra hne
      obtain ⟨hE, hS⟩ := not_or.mp hne
      rcases le_or_gt 1 β.n with hn | hn
      · refine split1 dpSubExcep1 β effS1 (show 0 ≤ β.n - 1 by omega)
          (show 0 ≤ (β.n - 1) + (β.m ⟨0, Nat.zero_lt_one⟩ - (-1)) by omega) ?_ hdec
        show 1 ≤ (β.n - 1) + ((β.n - 1) + (β.m ⟨0, Nat.zero_lt_one⟩ - (-1)))
        by_contra hc
        exact hS (ext1 _ _ (show β.n = 1 by omega)
          (show β.m ⟨0, Nat.zero_lt_one⟩ = -1 by omega))
      · refine split1 (dpExcep ⟨0, Nat.zero_lt_one⟩) β effE1 (show 0 ≤ β.n - 0 by omega)
          (show 0 ≤ (β.n - 0) + (β.m ⟨0, Nat.zero_lt_one⟩ - 1) by omega) ?_ hdec
        show 1 ≤ (β.n - 0) + ((β.n - 0) + (β.m ⟨0, Nat.zero_lt_one⟩ - 1))
        by_contra hc
        exact hE (ext1 _ _ (show β.n = 0 by omega)
          (show β.m ⟨0, Nat.zero_lt_one⟩ = 1 by omega))
    · rintro (rfl | rfl)
      · refine ⟨effE1, fun β₁ β₂ e₁ e₂ he => ?_⟩
        have w := wt1 β₁ β₂ e₁ e₂
        rw [he] at w
        exact absurd w (by decide)
      · refine ⟨effS1, fun β₁ β₂ e₁ e₂ he => ?_⟩
        have w := wt1 β₁ β₂ e₁ e₂
        rw [he] at w
        exact absurd w (by decide)
  have p2c : ¬ IsIndecomposable Eff1 (dpLine 1) := by
    rintro ⟨-, hdec⟩
    exact hdec dpSubExcep1 (dpExcep ⟨0, Nat.zero_lt_one⟩) effS1 effE1
      (ext1 _ _ (by decide) (by decide))
  -- Part 2, k = 2
  have ext2 : ∀ β γ : DPClass 2, β.n = γ.n →
      β.m ⟨0, Nat.zero_lt_two⟩ = γ.m ⟨0, Nat.zero_lt_two⟩ →
      β.m ⟨1, Nat.one_lt_two⟩ = γ.m ⟨1, Nat.one_lt_two⟩ → β = γ := by
    intro β γ h h0 h1
    refine mkeq 2 β γ h (funext fun i => ?_)
    obtain ⟨i, hi⟩ := i
    interval_cases i
    · exact h0
    · exact h1
  have eff2iff : ∀ β : DPClass 2, Eff2 β ↔
      (0 ≤ β.n ∧ 0 ≤ β.m ⟨0, Nat.zero_lt_two⟩ + β.n ∧ 0 ≤ β.m ⟨1, Nat.one_lt_two⟩ + β.n ∧
        1 ≤ β.n + (β.m ⟨0, Nat.zero_lt_two⟩ + β.n) + (β.m ⟨1, Nat.one_lt_two⟩ + β.n)) := by
    intro β
    constructor
    · rintro ⟨a, b, c, h, hn, h0, h1⟩
      have h0' : β.m ⟨0, Nat.zero_lt_two⟩ = (a : ℤ) - c := h0
      have h1' : β.m ⟨1, Nat.one_lt_two⟩ = (b : ℤ) - c := h1
      refine ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨hc, ha, hb, hs⟩
      exact ⟨(β.m ⟨0, Nat.zero_lt_two⟩ + β.n).toNat, (β.m ⟨1, Nat.one_lt_two⟩ + β.n).toNat,
        β.n.toNat, by omega, by omega, by omega, by omega⟩
  have split2 : ∀ (G β : DPClass 2), Eff2 G → 0 ≤ β.n - G.n →
      0 ≤ (β.m ⟨0, Nat.zero_lt_two⟩ - G.m ⟨0, Nat.zero_lt_two⟩) + (β.n - G.n) →
      0 ≤ (β.m ⟨1, Nat.one_lt_two⟩ - G.m ⟨1, Nat.one_lt_two⟩) + (β.n - G.n) →
      1 ≤ (β.n - G.n) +
        ((β.m ⟨0, Nat.zero_lt_two⟩ - G.m ⟨0, Nat.zero_lt_two⟩) + (β.n - G.n)) +
        ((β.m ⟨1, Nat.one_lt_two⟩ - G.m ⟨1, Nat.one_lt_two⟩) + (β.n - G.n)) →
      (∀ β₁ β₂ : DPClass 2, Eff2 β₁ → Eff2 β₂ → dpAdd β₁ β₂ ≠ β) → False := by
    intro G β hG h1 h2 h3 h4 hdec
    exact hdec G ⟨β.n - G.n, fun i => β.m i - G.m i⟩ hG
      ((eff2iff _).mpr ⟨h1, h2, h3, h4⟩)
      (ext2 _ _ (show G.n + (β.n - G.n) = β.n by ring)
        (show G.m ⟨0, Nat.zero_lt_two⟩ +
          (β.m ⟨0, Nat.zero_lt_two⟩ - G.m ⟨0, Nat.zero_lt_two⟩) =
          β.m ⟨0, Nat.zero_lt_two⟩ by ring)
        (show G.m ⟨1, Nat.one_lt_two⟩ +
          (β.m ⟨1, Nat.one_lt_two⟩ - G.m ⟨1, Nat.one_lt_two⟩) =
          β.m ⟨1, Nat.one_lt_two⟩ by ring))
  have effE20 : Eff2 (dpExcep ⟨0, Nat.zero_lt_two⟩) :=
    (eff2iff _).mpr ⟨by decide, by decide, by decide, by decide⟩
  have effE21 : Eff2 (dpExcep ⟨1, Nat.one_lt_two⟩) :=
    (eff2iff _).mpr ⟨by decide, by decide, by decide, by decide⟩
  have effL2 : Eff2 dpLine2 := (eff2iff _).mpr ⟨by decide, by decide, by decide, by decide⟩
  have wt2 : ∀ β₁ β₂ : DPClass 2, Eff2 β₁ → Eff2 β₂ →
      2 ≤ (dpAdd β₁ β₂).n + ((dpAdd β₁ β₂).m ⟨0, Nat.zero_lt_two⟩ + (dpAdd β₁ β₂).n) +
        ((dpAdd β₁ β₂).m ⟨1, Nat.one_lt_two⟩ + (dpAdd β₁ β₂).n) := by
    intro β₁ β₂ e₁ e₂
    obtain ⟨a1, a2, a3, a4⟩ := (eff2iff _).mp e₁
    obtain ⟨b1, b2, b3, b4⟩ := (eff2iff _).mp e₂
    show 2 ≤ (β₁.n + β₂.n) +
      ((β₁.m ⟨0, Nat.zero_lt_two⟩ + β₂.m ⟨0, Nat.zero_lt_two⟩) + (β₁.n + β₂.n)) +
      ((β₁.m ⟨1, Nat.one_lt_two⟩ + β₂.m ⟨1, Nat.one_lt_two⟩) + (β₁.n + β₂.n))
    omega
  have p2d : ∀ β : DPClass 2, IsIndecomposable Eff2 β ↔
      β = dpExcep ⟨0, Nat.zero_lt_two⟩ ∨ β = dpExcep ⟨1, Nat.one_lt_two⟩ ∨ β = dpLine2 := by
    intro β
    constructor
    · rintro ⟨heff, hdec⟩
      obtain ⟨hc, ha, hb, hs⟩ := (eff2iff _).mp heff
      by_contra hne
      obtain ⟨hE0, hne'⟩ := not_or.mp hne
      obtain ⟨hE1, hL⟩ := not_or.mp hne'
      by_cases h0 : 1 ≤ β.m ⟨0, Nat.zero_lt_two⟩ + β.n
      · refine split2 (dpExcep ⟨0, Nat.zero_lt_two⟩) β effE20 (show 0 ≤ β.n - 0 by omega)
          (show 0 ≤ (β.m ⟨0, Nat.zero_lt_two⟩ - 1) + (β.n - 0) by omega)
          (show 0 ≤ (β.m ⟨1, Nat.one_lt_two⟩ - 0) + (β.n - 0) by omega) ?_ hdec
        show 1 ≤ (β.n - 0) + ((β.m ⟨0, Nat.zero_lt_two⟩ - 1) + (β.n - 0)) +
          ((β.m ⟨1, Nat.one_lt_two⟩ - 0) + (β.n - 0))
        by_contra hcc
        exact hE0 (ext2 _ _ (show β.n = 0 by omega)
          (show β.m ⟨0, Nat.zero_lt_two⟩ = 1 by omega)
          (show β.m ⟨1, Nat.one_lt_two⟩ = 0 by omega))
      · by_cases h1 : 1 ≤ β.m ⟨1, Nat.one_lt_two⟩ + β.n
        · refine split2 (dpExcep ⟨1, Nat.one_lt_two⟩) β effE21 (show 0 ≤ β.n - 0 by omega)
            (show 0 ≤ (β.m ⟨0, Nat.zero_lt_two⟩ - 0) + (β.n - 0) by omega)
            (show 0 ≤ (β.m ⟨1, Nat.one_lt_two⟩ - 1) + (β.n - 0) by omega) ?_ hdec
          show 1 ≤ (β.n - 0) + ((β.m ⟨0, Nat.zero_lt_two⟩ - 0) + (β.n - 0)) +
            ((β.m ⟨1, Nat.one_lt_two⟩ - 1) + (β.n - 0))
          by_contra hcc
          exact hE1 (ext2 _ _ (show β.n = 0 by omega)
            (show β.m ⟨0, Nat.zero_lt_two⟩ = 0 by omega)
            (show β.m ⟨1, Nat.one_lt_two⟩ = 1 by omega))
        · refine split2 dpLine2 β effL2 (show 0 ≤ β.n - 1 by omega)
            (show 0 ≤ (β.m ⟨0, Nat.zero_lt_two⟩ - (-1)) + (β.n - 1) by omega)
            (show 0 ≤ (β.m ⟨1, Nat.one_lt_two⟩ - (-1)) + (β.n - 1) by omega) ?_ hdec
          show 1 ≤ (β.n - 1) + ((β.m ⟨0, Nat.zero_lt_two⟩ - (-1)) + (β.n - 1)) +
            ((β.m ⟨1, Nat.one_lt_two⟩ - (-1)) + (β.n - 1))
          by_contra hcc
          exact hL (ext2 _ _ (show β.n = 1 by omega)
            (show β.m ⟨0, Nat.zero_lt_two⟩ = -1 by omega)
            (show β.m ⟨1, Nat.one_lt_two⟩ = -1 by omega))
    · rintro (rfl | rfl | rfl)
      · refine ⟨effE20, fun β₁ β₂ e₁ e₂ he => ?_⟩
        have w := wt2 β₁ β₂ e₁ e₂
        rw [he] at w
        exact absurd w (by decide)
      · refine ⟨effE21, fun β₁ β₂ e₁ e₂ he => ?_⟩
        have w := wt2 β₁ β₂ e₁ e₂
        rw [he] at w
        exact absurd w (by decide)
      · refine ⟨effL2, fun β₁ β₂ e₁ e₂ he => ?_⟩
        have w := wt2 β₁ β₂ e₁ e₂
        rw [he] at w
        exact absurd w (by decide)
  have p2e : ¬ IsIndecomposable Eff2 (dpLine 2) := by
    rintro ⟨-, hdec⟩
    exact hdec dpLine2 ⟨0, fun _ => 1⟩ effL2
      ((eff2iff _).mpr ⟨by decide, by decide, by decide, by decide⟩)
      (ext2 _ _ (by decide) (by decide) (by decide))
  have P2 : Part2 := ⟨p2a, p2b, p2c, p2d, p2e⟩
  -- Part 3
  have exc : ∀ (k : ℕ) (β : DPClass k), IsExceptional β →
      finIntSum k (fun i => β.m i * β.m i) = β.n * β.n + 1 ∧
      finIntSum k β.m = 1 - 3 * β.n := by
    rintro k β ⟨hd, ha⟩
    rw [hac] at ha
    have hd' : β.n * β.n - finIntSum k (fun i => β.m i * β.m i) = -1 := hd
    exact ⟨by linarith, by linarith⟩
  have bnd1 : ∀ kz n : ℤ, 0 ≤ kz → kz ≤ 8 →
      (9 - kz) * n * n - 6 * n + (1 - kz) ≤ 0 → -1 ≤ n ∧ n ≤ 7 := by
    intro kz n h0 h8 hq
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hc' : n ≤ -2 := by omega
      interval_cases kz <;> nlinarith
    · by_contra hc
      have hc' : 8 ≤ n := by omega
      interval_cases kz <;> nlinarith
  have bnd2 : ∀ (k : ℕ) (n : ℤ), k ≤ 8 → -1 ≤ n → n ≤ 7 →
      (9 - (k : ℤ)) * n * n - 6 * n + (1 - (k : ℤ)) ≤ 0 →
      ¬ (k = 8 ∧ n = -1) → ¬ (k = 8 ∧ n = 7) →
      0 ≤ n ∧ n ≤ (maxExcepDeg k : ℤ) := by
    intro k n hk h1 h2 hq ha hb
    interval_cases k <;> interval_cases n <;> simp only [maxExcepDeg] <;> omega
  have zo : ∀ (k : ℕ) (f : Fin k → ℤ) (s : ℤ), s = 1 ∨ s = -1 →
      finIntSum k (fun i => f i * f i) + s * finIntSum k f = 0 →
      ∀ i, f i * (f i + s) = 0 := by
    intro k f s hs h
    have nn : ∀ m : ℤ, 0 ≤ m * (m + s) := by
      intro m
      rcases hs with rfl | rfl
      · rcases le_or_gt 0 m with hm | hm
        · exact mul_nonneg hm (by linarith)
        · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -m by linarith)
            (show (0 : ℤ) ≤ -m - 1 by linarith)]
      · rcases le_or_gt m 0 with hm | hm
        · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -m by linarith)
            (show (0 : ℤ) ≤ 1 - m by linarith)]
        · exact mul_nonneg (by linarith) (by linarith)
    have fe : (fun i : Fin k => f i * (f i + s)) = fun i => f i * f i + s * f i := by
      funext i
      ring
    have hsum : finIntSum k (fun i => f i * (f i + s)) = 0 := by
      rw [fe, Sadd, Smul]
      exact h
    exact Szero k _ (fun i => nn (f i)) hsum
  have p3a : ∀ β : DPClass 0, ¬ IsExceptional β := by
    intro β he
    obtain ⟨hQ, -⟩ := exc 0 β he
    have h0 : (0 : ℤ) = β.n * β.n + 1 := hQ
    nlinarith [mul_self_nonneg β.n]
  have p3b : ∀ (k : ℕ), k ≤ 8 → ∀ β : DPClass k, IsExceptional β →
      (9 - (k : ℤ)) * β.n * β.n - 6 * β.n + (1 - (k : ℤ)) ≤ 0 ∧
      0 ≤ β.n ∧ β.n ≤ (maxExcepDeg k : ℤ) := by
    intro k hk β he
    obtain ⟨hQ, hS⟩ := exc k β he
    have hcs := CS' k β.m
    rw [hS, hQ] at hcs
    have hq : (9 - (k : ℤ)) * β.n * β.n - 6 * β.n + (1 - (k : ℤ)) ≤ 0 := by linarith
    have hb := bnd1 k β.n (Nat.cast_nonneg k) (by exact_mod_cast hk) hq
    have h8 : ∀ v : ℤ, k = 8 → β.n = v → (1 - 3 * v) * (1 - 3 * v) = 8 * (v * v + 1) →
        ¬ ((8 : ℤ) ∣ 1 - 3 * v) → False := by
      intro v hk8 hn heq hnd
      have hkz : (k : ℤ) = 8 := by exact_mod_cast hk8
      have h := CSeq k β.m (by rw [hkz, hS, hQ, hn]; linarith) ⟨0, by omega⟩
      rw [hkz, hS, hn] at h
      exact hnd ⟨_, h.symm⟩
    exact ⟨hq, bnd2 k β.n hk hb.1 hb.2 hq
      (fun h => h8 (-1) h.1 h.2 (by norm_num) (by decide))
      (fun h => h8 7 h.1 h.2 (by norm_num) (by decide))⟩
  have p3c : ∀ (k : ℕ) (β : DPClass k), IsExceptional β → β.n = 0 →
      ∃ i : Fin k, β = dpExcep i := by
    intro k β he hn
    obtain ⟨hQ, hS⟩ := exc k β he
    rw [hn] at hQ hS
    have hz := zo k β.m (-1) (Or.inr rfl) (by linarith)
    have h01 : ∀ i, β.m i = 0 ∨ β.m i = 1 :=
      fun i => (mul_eq_zero.mp (hz i)).imp id (fun h => by linarith)
    obtain ⟨i, hi1, hi0⟩ :=
      uniq k β.m (fun i => by rcases h01 i with h | h <;> omega) (by linarith)
    refine ⟨i, mkeq k β (dpExcep i) hn (funext fun j => ?_)⟩
    show β.m j = if j = i then 1 else 0
    by_cases h : j = i
    · rw [if_pos h, h]
      exact hi1
    · rw [if_neg h]
      exact hi0 j h
  have p3d : ∀ (k : ℕ) (β : DPClass k), IsExceptional β → β.n = 1 →
      (∀ i : Fin k, β.m i = 0 ∨ β.m i = -1) ∧ finIntSum k β.m = -2 := by
    intro k β he hn
    obtain ⟨hQ, hS⟩ := exc k β he
    rw [hn] at hQ hS
    have hz := zo k β.m 1 (Or.inl rfl) (by linarith)
    exact ⟨fun i => (mul_eq_zero.mp (hz i)).imp id (fun h => by linarith), by linarith⟩
  have p3e : ∀ (k : ℕ) (β : DPClass k), IsExceptional β → β.n = 2 →
      (∀ i : Fin k, β.m i = 0 ∨ β.m i = -1) ∧ finIntSum k β.m = -5 := by
    intro k β he hn
    obtain ⟨hQ, hS⟩ := exc k β he
    rw [hn] at hQ hS
    have hz := zo k β.m 1 (Or.inl rfl) (by linarith)
    exact ⟨fun i => (mul_eq_zero.mp (hz i)).imp id (fun h => by linarith), by linarith⟩
  have P3 : Part3 := ⟨p3a, p3b, p3c, p3d, p3e⟩
  -- Part 4
  have p4a : ∃ cs : List (DPClass 3), cs.length = 6 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 3 := by
    refine ⟨[⟨0, fun j => if j.1 = 0 then 1 else 0⟩, ⟨0, fun j => if j.1 = 1 then 1 else 0⟩,
      ⟨0, fun j => if j.1 = 2 then 1 else 0⟩, ⟨1, fun j => if j.1 = 2 then 0 else -1⟩,
      ⟨1, fun j => if j.1 = 1 then 0 else -1⟩, ⟨1, fun j => if j.1 = 0 then 0 else -1⟩],
      rfl, ?_, mkeq 3 _ _ (by decide +kernel) (funext (by decide +kernel))⟩
    intro c hc
    repeat
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨by decide +kernel, by decide +kernel⟩
    cases hc
  have p4b : ∃ cs : List (DPClass 6), cs.length = 3 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 6 := by
    refine ⟨[⟨1, fun j => if j.1 < 2 then -1 else 0⟩,
      ⟨1, fun j => if j.1 < 2 then 0 else if j.1 < 4 then -1 else 0⟩,
      ⟨1, fun j => if j.1 < 4 then 0 else -1⟩],
      rfl, ?_, mkeq 6 _ _ (by decide +kernel) (funext (by decide +kernel))⟩
    intro c hc
    repeat
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨by decide +kernel, by decide +kernel⟩
    cases hc
  have p4c : ∃ cs : List (DPClass 7), cs.length = 2 ∧ (∀ c ∈ cs, IsExceptional c) ∧
      dpListSum cs = antiCan 7 := by
    refine ⟨[⟨1, fun j => if j.1 < 2 then -1 else 0⟩,
      ⟨2, fun j => if j.1 < 2 then 0 else -1⟩],
      rfl, ?_, mkeq 7 _ _ (by decide +kernel) (funext (by decide +kernel))⟩
    intro c hc
    repeat
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨by decide +kernel, by decide +kernel⟩
    cases hc
  have p4d : ∀ (Eff : DPClass 8 → Prop),
      (∀ γ, Eff γ → 1 ≤ acDeg γ) → Eff (antiCan 8) → IsIndecomposable Eff (antiCan 8) :=
    fun Eff hpos heff => indec 8 Eff (antiCan 8) hpos heff (by decide +kernel)
  have p4e : ∀ β : DPClass 8, acDeg β = 1 → 0 ≤ dpDot β β → β = antiCan 8 := by
    intro β h1 h0
    rcases f8 β h1 (by linarith) with ⟨hd, -⟩ | h
    · omega
    · exact h
  have P4 : Part4 := ⟨p4a, p4b, p4c, p4d, p4e⟩
  exact ⟨P1, P2, P3, P4⟩
