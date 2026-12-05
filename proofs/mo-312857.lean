import OMAStatements.S_mo_312857
import Mathlib

/-!
For intervals `I = [a, b]` and `J = [c, d]`, the maps `I → J` are the multiples of the indicator
of `I ∩ J` when `c ≤ a ≤ d ≤ b`, and zero otherwise. Hence `OneArrowEnd I J` holds exactly when
`c ≤ a ≤ d ≤ b` and not `a ≤ c ≤ b ≤ d`, i.e. (for `I ≠ J`) when `c ≤ a ≤ d ≤ b`. Counting the
weakly increasing quadruples in `[0, m]` and removing the diagonal gives
`C(m+4, 4) - C(m+2, 2)`, which is the claimed value.
-/

open OMA.S_mo_312857 in
theorem OMA.solution : type_of% @OMA.S_mo_312857.main := by
  intro k _ m
  have hIv : ∀ I : Interval (m+1), (I.2 : ℕ) ≤ I.1 := fun I => Nat.lt_succ_iff.mp I.2.isLt
  have hII : ∀ I : Interval (m+1), (I.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ I.1 ∧ (I.1 : ℕ) ≤ I.1 :=
    fun I => ⟨le_refl _, hIv I, le_refl _⟩
  have hA : ∀ (I J : Interval (m+1)) (f : ℕ → k), IsMap k I J f →
      ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) →
      f = fun t => f I.2 * canonical k I J t := by
    intro I J f hf hc
    funext t
    by_cases ht : Contains I t ∧ Contains J t
    · have h := hf.2 I.2 t ht.1.1
      have h1 : Contains J I.2 ∧ Contains J t := by
        simp only [Contains, left, right] at ht ⊢
        omega
      have h2 : Contains I I.2 ∧ Contains I t := by
        simp only [Contains, left, right] at ht ⊢
        omega
      simp only [transition, if_pos h1, if_pos h2, one_mul, mul_one] at h
      simp only [canonical, if_pos ht, mul_one]
      exact h.symm
    · rw [hf.1 t ht]
      simp only [canonical, if_neg ht, mul_zero]
  have hB : ∀ (I J : Interval (m+1)) (f : ℕ → k), IsMap k I J f →
      ¬((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) → f = 0 := by
    intro I J f hf hc
    funext t
    by_cases ht : Contains I t ∧ Contains J t
    · have ht' := ht
      simp only [Contains, left, right] at ht'
      by_cases hca : (J.2 : ℕ) ≤ I.2
      · have h := hf.2 t J.1 (by omega)
        have h1 : Contains J t ∧ Contains J J.1 := by
          simp only [Contains, left, right]
          omega
        have h2 : ¬(Contains I t ∧ Contains I J.1) := by
          simp only [Contains, left, right]
          omega
        simp only [transition, if_pos h1, if_neg h2, one_mul, mul_zero] at h
        exact h
      · have h := hf.2 I.2 t (by omega)
        have h1 : ¬(Contains J I.2 ∧ Contains J t) := by
          simp only [Contains, left, right]
          omega
        have h2 : Contains I I.2 ∧ Contains I t := by
          simp only [Contains, left, right]
          omega
        simp only [transition, if_neg h1, if_pos h2, zero_mul, mul_one] at h
        exact h.symm
    · exact hf.1 t ht
  have hC : ∀ (I J : Interval (m+1)) (x : k),
      ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) →
      IsMap k I J (fun t => x * canonical k I J t) := by
    intro I J x hc
    refine ⟨fun t ht => ?_, fun s t hst => ?_⟩
    · simp only [canonical, if_neg ht, mul_zero]
    · simp only [transition, canonical]
      split_ifs <;> simp only [Contains, left, right] at * <;> first | omega | simp
  have hcan : ∀ I J : Interval (m+1),
      ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) → canonical k I J I.2 = 1 := by
    intro I J hc
    have h : Contains I I.2 ∧ Contains J I.2 := by
      simp only [Contains, left, right]
      have := hIv I
      omega
    simp only [canonical, if_pos h]
  have hLine : ∀ I J : Interval (m+1),
      ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) →
      ∀ f, IsMap k I J f ↔ Line k (canonical k I J) f := by
    intro I J hc f
    constructor
    · intro hf
      exact ⟨f I.2, hA I J f hf hc⟩
    · rintro ⟨x, rfl⟩
      exact hC I J x hc
  have hOAE : ∀ I J : Interval (m+1), OneArrowEnd k I J ↔
      (((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) ∧
        ¬((I.2 : ℕ) ≤ J.2 ∧ (J.2 : ℕ) ≤ I.1 ∧ (I.1 : ℕ) ≤ J.1)) := by
    intro I J
    constructor
    · rintro ⟨-, -, ⟨g, hg, hIJ⟩, hJI⟩
      have hcIJ : (J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1 := by
        by_contra hc
        exact hg (hB I J g ((hIJ g).2 ⟨1, funext fun t => (one_mul (g t)).symm⟩) hc)
      refine ⟨hcIJ, fun hc => ?_⟩
      have h0 := (hJI _).1 (hC J I 1 hc)
      have h1 := congrFun h0 J.2
      simp only [one_mul, hcan J I hc, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · rintro ⟨hc, hnc⟩
      refine ⟨hLine I I (hII I), hLine J J (hII J), ⟨canonical k I J, fun h0 => ?_, hLine I J hc⟩,
        fun f => ⟨fun hf => hB J I f hf hnc, fun hf => ?_⟩⟩
      · have h1 := congrFun h0 I.2
        rw [hcan I J hc] at h1
        exact one_ne_zero h1
      · subst hf
        exact ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩
  have hext : ∀ I J : Interval (m+1), (I.2 : ℕ) = J.2 → (I.1 : ℕ) = J.1 → I = J := by
    rintro ⟨b, a⟩ ⟨d, c⟩ h1 h2
    have hbd : b = d := Fin.ext h2
    subst hbd
    have hac : a = c := Fin.ext h1
    subst hac
    rfl
  have hne : ∀ I J : Interval (m+1), I ≠ J →
      ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) →
      ¬((I.2 : ℕ) ≤ J.2 ∧ (J.2 : ℕ) ≤ I.1 ∧ (I.1 : ℕ) ≤ J.1) := by
    intro I J hIJ hc hc'
    exact hIJ (hext I J (by omega) (by omega))
  have hkey : ∀ p : Interval (m+1) × Interval (m+1), (p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2) ↔
      (p.1 ≠ p.2 ∧ ((p.2.2 : ℕ) ≤ p.1.2 ∧ (p.1.2 : ℕ) ≤ p.2.1 ∧ (p.2.1 : ℕ) ≤ p.1.1)) := by
    intro p
    rw [hOAE]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hne _ _ h1 h2⟩
  have hcard : Nat.card {p : Interval (m+1) × Interval (m+1) //
      p.1 ≠ p.2 ∧ ((p.2.2 : ℕ) ≤ p.1.2 ∧ (p.1.2 : ℕ) ≤ p.2.1 ∧ (p.2.1 : ℕ) ≤ p.1.1)} =
      ∑ I : Interval (m+1), ∑ J : Interval (m+1),
        if I ≠ J ∧ ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hsumI : ∀ F : ℕ → ℕ → ℕ, ∑ I : Interval (m+1), F I.1 I.2 =
      ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), F b a := by
    intro F
    rw [Fintype.sum_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (b+1), F b a) (m+1)]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun a => F b a) (b+1)
  have hin : ∀ a b : ℕ, a ≤ b → b < m + 1 →
      ∑ d ∈ Finset.range (m+1), ∑ c ∈ Finset.range (d+1),
        (if c ≤ a ∧ a ≤ d ∧ d ≤ b then 1 else 0) = (b + 1 - a) * (a + 1) := by
    intro a b hab hb
    have h1 : ∀ d ∈ Finset.range (m+1), ∑ c ∈ Finset.range (d+1),
        (if c ≤ a ∧ a ≤ d ∧ d ≤ b then 1 else 0) = if a ≤ d ∧ d ≤ b then a + 1 else 0 := by
      intro d _
      by_cases hd : a ≤ d ∧ d ≤ b
      · rw [if_pos hd, ← Finset.card_filter]
        have h : Finset.filter (fun c => c ≤ a ∧ a ≤ d ∧ d ≤ b) (Finset.range (d+1)) =
            Finset.range (a+1) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor <;> intro h <;> omega
        rw [h, Finset.card_range]
      · rw [if_neg hd]
        exact Finset.sum_eq_zero fun c _ => if_neg fun h => hd h.2
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have h : Finset.filter (fun d => a ≤ d ∧ d ≤ b) (Finset.range (m+1)) = Finset.Icc a b := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor <;> intro h <;> omega
    rw [h, Nat.card_Icc]
  have hrow : ∀ I : Interval (m+1), ∑ J : Interval (m+1),
      (if ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0) =
        ((I.1 : ℕ) + 1 - I.2) * ((I.2 : ℕ) + 1) := by
    intro I
    rw [hsumI (fun d c => if c ≤ (I.2 : ℕ) ∧ (I.2 : ℕ) ≤ d ∧ d ≤ (I.1 : ℕ) then 1 else 0)]
    exact hin I.2 I.1 (hIv I) I.1.isLt
  have hsplit : (∑ I : Interval (m+1), ∑ J : Interval (m+1),
        if I ≠ J ∧ ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0) +
      ∑ I : Interval (m+1), 1 =
      ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), (b + 1 - a) * (a + 1) := by
    rw [← Finset.sum_add_distrib, ← hsumI (fun b a => (b + 1 - a) * (a + 1))]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← hrow I]
    have h : ∀ J : Interval (m+1),
        (if ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0) =
        (if I ≠ J ∧ ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0) +
          (if I = J then 1 else 0) := by
      intro J
      by_cases hIJ : I = J
      · subst hIJ
        rw [if_pos (hII I), if_neg (fun h' => h'.1 rfl), if_pos rfl, zero_add]
      · rw [if_neg hIJ, add_zero]
        simp only [ne_eq, hIJ, not_false_eq_true, true_and]
    rw [Finset.sum_congr rfl fun J _ => h J, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ I)]
  have hgauss : ∀ N : ℕ, 2 * ∑ a ∈ Finset.range N, (a + 1) = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hconv : ∀ b : ℕ, 6 * ∑ a ∈ Finset.range (b+1), (b + 1 - a) * (a + 1) =
      (b + 1) * (b + 2) * (b + 3) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      have hs : ∑ a ∈ Finset.range (b+1+1), (b + 1 + 1 - a) * (a + 1) =
          ∑ a ∈ Finset.range (b+1+1), (b + 1 - a) * (a + 1) +
            ∑ a ∈ Finset.range (b+1+1), (a + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        have h : b + 1 + 1 - a = (b + 1 - a) + 1 := by omega
        rw [h]
        ring
      rw [hs, Finset.sum_range_succ (fun a => (b + 1 - a) * (a + 1)) (b+1), Nat.sub_self,
        zero_mul, add_zero]
      have hg := hgauss (b+1+1)
      linarith
  have htotal : ∀ N : ℕ, 24 * ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range (b+1),
      (b + 1 - a) * (a + 1) = N * (N + 1) * (N + 2) * (N + 3) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h := hconv N
      linarith
  have hD : 2 * ∑ I : Interval (m+1), 1 = (m + 1) * (m + 1 + 1) := by
    rw [hsumI (fun _ _ => 1)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact hgauss (m+1)
  have hT := htotal (m+1)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hkey), hcard]
  generalize (∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), (b + 1 - a) * (a + 1)) = T
    at hsplit hT
  generalize (∑ I : Interval (m+1), 1) = D at hsplit hD
  generalize (∑ I : Interval (m+1), ∑ J : Interval (m+1),
        if I ≠ J ∧ ((J.2 : ℕ) ≤ I.2 ∧ (I.2 : ℕ) ≤ J.1 ∧ (J.1 : ℕ) ≤ I.1) then 1 else 0) = S
    at hsplit ⊢
  linarith
