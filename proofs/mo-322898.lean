import OMAStatements.S_mo_322898
import Mathlib

/-!
The basis is the set of minimal elements of the generator list for the pointwise order.
Monomial ideal membership gives a generator below the leading exponent, and well-foundedness
gives a minimal one below it. The scan keeps exactly the undominated exponents of the
degree-filtered list, with at most one test per pair.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322898.main := by
  intro n K _ m s I
  have U1 : ∀ (a : OMA.S_mo_322898.Exp n) (pool : List (OMA.S_mo_322898.Exp n)),
      (OMA.S_mo_322898.undominated a pool).2 ≤ pool.length := by
    intro a pool
    induction pool with
    | nil => simp [OMA.S_mo_322898.undominated]
    | cons b bs ih =>
      simp only [OMA.S_mo_322898.undominated]
      split_ifs
      · simp
      · simp only [List.length_cons]
        omega
  have U2 : ∀ (a : OMA.S_mo_322898.Exp n) (pool : List (OMA.S_mo_322898.Exp n)),
      (OMA.S_mo_322898.undominated a pool).1 = true ↔ ∀ b ∈ pool, ¬ b < a := by
    intro a pool
    induction pool with
    | nil => simp [OMA.S_mo_322898.undominated]
    | cons b bs ih =>
      simp only [OMA.S_mo_322898.undominated]
      split_ifs with h
      · constructor
        · intro h'
          cases h'
        · intro h'
          exact absurd h (h' b List.mem_cons_self)
      · rw [ih]
        simp [h]
  have S1 : ∀ (pool as : List (OMA.S_mo_322898.Exp n)),
      (OMA.S_mo_322898.scan pool as).2 ≤ as.length * pool.length := by
    intro pool as
    induction as with
    | nil => simp [OMA.S_mo_322898.scan]
    | cons a as ih =>
      simp only [OMA.S_mo_322898.scan, List.length_cons, Nat.succ_mul]
      have := U1 a pool
      omega
  have S2 : ∀ (pool as : List (OMA.S_mo_322898.Exp n)) (a : OMA.S_mo_322898.Exp n),
      a ∈ (OMA.S_mo_322898.scan pool as).1 ↔ a ∈ as ∧ ∀ b ∈ pool, ¬ b < a := by
    intro pool as
    induction as with
    | nil => simp [OMA.S_mo_322898.scan]
    | cons c as ih =>
      intro a
      simp only [OMA.S_mo_322898.scan]
      split_ifs with h
      · rw [List.mem_cons, ih, List.mem_cons]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, (U2 _ _).mp h⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · rw [ih, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd ((U2 _ _).mpr h2) h
          · exact ⟨h1, h2⟩
  have T : ∀ a : OMA.S_mo_322898.Exp n,
      (OMA.S_mo_322898.term K a).totalDegree = ∑ i, a i := by
    intro a
    show (MvPolynomial.monomial a (1 : K)).totalDegree = _
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have Mono : ∀ b a : OMA.S_mo_322898.Exp n, b ≤ a → ∑ i, b i ≤ ∑ i, a i :=
    fun b a h => Finset.sum_le_sum fun i _ => h i
  have hmin : ∀ c ∈ s, ∃ a, (a ∈ s ∧ ∀ b ∈ s, ¬ b < a) ∧ a ≤ c := by
    intro c hc
    obtain ⟨a, ⟨has, hac⟩, ha⟩ := (wellFounded_lt (α := OMA.S_mo_322898.Exp n)).has_min
      {b | b ∈ s ∧ b ≤ c} ⟨c, hc, le_rfl⟩
    exact ⟨a, ⟨has, fun b hb hlt => ha b ⟨hb, (le_of_lt hlt).trans hac⟩ hlt⟩, hac⟩
  refine ⟨{a | a ∈ s ∧ ∀ b ∈ s, ¬ b < a}, (List.finite_toSet s).subset fun a h => h.1,
    fun a ha => Ideal.subset_span ⟨a, ha.1, rfl⟩, ?_, ?_, ?_⟩
  · intro f hf hf0
    obtain ⟨c, hcs, hc⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp hf (m.degree f)
      ((m.degree_mem_support_iff f).mpr hf0)
    obtain ⟨a, ha, hac⟩ := hmin c hcs
    refine ⟨a, ha, ?_⟩
    unfold MonomialOrder.leadingTerm
    exact MvPolynomial.monomial_dvd_monomial.mpr ⟨Or.inr (hac.trans hc), one_dvd _⟩
  · intro a ha b hb hab
    by_contra hne
    exact hb.2 a ha.1 (lt_of_le_of_ne hab hne)
  · intro d
    have hlow : OMA.S_mo_322898.low s d =
        OMA.S_mo_322898.scan (s.filter fun a => decide ((∑ i, a i) ≤ d))
          (s.filter fun a => decide ((∑ i, a i) ≤ d)) := rfl
    rw [hlow]
    refine ⟨(S1 _ _).trans (Nat.mul_le_mul (List.length_filter_le _ _)
      (List.length_filter_le _ _)), fun a => ?_⟩
    rw [S2, T, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨has, had⟩, hmn⟩
      exact ⟨⟨has, fun b hb hlt => hmn b (List.mem_filter.mpr
        ⟨hb, decide_eq_true_eq.mpr ((Mono b a (le_of_lt hlt)).trans had)⟩) hlt⟩, had⟩
    · rintro ⟨⟨has, hmn⟩, had⟩
      exact ⟨⟨has, had⟩, fun b hb => hmn b (List.mem_filter.mp hb).1⟩
