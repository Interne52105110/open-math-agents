import OMAStatements.S_mo_390331
import Mathlib

/-!
On a small open set every tropical polynomial agrees with one affine map with integer slopes, so
x + 2 X and y + 2 Y are affine there, with odd x-slope (resp. odd y-slope). An open subset of the
section graph would then contain an open set where one of x + 2 X = y + 2 Y, x + 2 X = 0,
y + 2 Y = 0 holds identically; each of these affine functions has an odd (nonzero) slope in some
coordinate direction, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390331.main := by
  have hcov : ∀ (C : OMA.S_mo_390331.TropicalAffine → Set (ℝ × ℝ)), (∀ q, IsClosed (C q)) →
      ∀ T : Finset OMA.S_mo_390331.TropicalAffine, ∀ V : Set (ℝ × ℝ), IsOpen V → V.Nonempty →
        (∀ p ∈ V, ∃ q ∈ T, p ∈ C q) →
        ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∃ q ∈ T, W ⊆ C q := by
    intro C hC T
    induction T using Finset.cons_induction with
    | empty =>
      intro V _ hne hc
      obtain ⟨p, hp⟩ := hne
      obtain ⟨q, hq, _⟩ := hc p hp
      simp at hq
    | cons a T _ ih =>
      intro V hV hne hc
      by_cases h : (V ∩ (C a)ᶜ).Nonempty
      · obtain ⟨W, hWo, hWn, hWs, q, hq, hWq⟩ := ih (V ∩ (C a)ᶜ) (hV.inter (hC a).isOpen_compl) h (by
          intro p hp
          obtain ⟨q, hq, hpq⟩ := hc p hp.1
          rcases Finset.mem_cons.mp hq with rfl | hq'
          · exact absurd hpq hp.2
          · exact ⟨q, hq', hpq⟩)
        exact ⟨W, hWo, hWn, hWs.trans Set.inter_subset_left, q, Finset.mem_cons.mpr (Or.inr hq), hWq⟩
      · refine ⟨V, hV, hne, subset_rfl, a, Finset.mem_cons.mpr (Or.inl rfl), ?_⟩
        intro p hp
        by_contra hpa
        exact h ⟨p, hp, hpa⟩
  have hpoly : ∀ g : ℝ × ℝ → ℝ, OMA.S_mo_390331.IsTropicalPolynomial g →
      ∀ V : Set (ℝ × ℝ), IsOpen V → V.Nonempty →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∃ q : OMA.S_mo_390331.TropicalAffine,
        ∀ p ∈ W, g p = (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c := by
    intro g hg V hV hne
    obtain ⟨S, -, hS⟩ := hg
    obtain ⟨W, hWo, hWn, hWs, q, hq, hWq⟩ := hcov
      (fun q => ⋂ r ∈ S, {p : ℝ × ℝ | (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c ≤
        (r.i : ℝ) * p.1 + (r.j : ℝ) * p.2 + r.c})
      (fun q => isClosed_iInter (fun r => isClosed_iInter (fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)))) S V hV hne (by
        intro p _
        obtain ⟨q, hq, hpq⟩ := (hS p).2
        refine ⟨q, hq, ?_⟩
        rw [Set.mem_iInter₂]
        intro r hr
        have h := (hS p).1 r hr
        rw [hpq] at h
        exact h)
    refine ⟨W, hWo, hWn, hWs, q, ?_⟩
    intro p hp
    have h1 := hWq hp
    rw [Set.mem_iInter₂] at h1
    obtain ⟨r, hr, hpr⟩ := (hS p).2
    have h2 : (q.i : ℝ) * p.1 + (q.j : ℝ) * p.2 + q.c ≤ (r.i : ℝ) * p.1 + (r.j : ℝ) * p.2 + r.c :=
      h1 r hr
    have h3 := (hS p).1 q hq
    linarith
  have h2s : ∀ V C D : Set (ℝ × ℝ), IsOpen V → V.Nonempty → IsClosed D → V ⊆ C ∪ D →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ (W ⊆ C ∨ W ⊆ D) := by
    intro V C D hV hne hD hsub
    by_cases h : (V ∩ Dᶜ).Nonempty
    · refine ⟨V ∩ Dᶜ, hV.inter hD.isOpen_compl, h, Set.inter_subset_left, Or.inl ?_⟩
      intro p hp
      rcases hsub hp.1 with h' | h'
      · exact h'
      · exact absurd h' hp.2
    · refine ⟨V, hV, hne, subset_rfl, Or.inr ?_⟩
      intro p hp
      by_contra hpD
      exact h ⟨p, hp, hpD⟩
  have hH : ∀ W : Set (ℝ × ℝ), IsOpen W → W.Nonempty → ∀ (F : ℝ × ℝ → ℝ) (k : ℤ) (m c : ℝ),
      (∀ p, F p = (2 * (k : ℝ) + 1) * p.1 + m * p.2 + c) → (∀ p ∈ W, F p = 0) → False := by
    intro W hW hne F k m c hF h0
    obtain ⟨p, hp⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p hp
    have hp' : ((p.1 + ε / 2, p.2) : ℝ × ℝ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · show |p.1 + ε / 2 - p.1| < ε
        rw [abs_lt]
        constructor <;> linarith
      · show |p.2 - p.2| < ε
        rw [sub_self, abs_zero]
        exact hε
    have e1 := hF p
    have e2 : F (p.1 + ε / 2, p.2) = (2 * (k : ℝ) + 1) * (p.1 + ε / 2) + m * p.2 + c := hF _
    rw [h0 p hp] at e1
    rw [h0 _ hp'] at e2
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by
      have : (2 * k + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hz : (2 * (k : ℝ) + 1) * ε = 0 := by linear_combination 2 * e1 - 2 * e2
    rcases mul_eq_zero.mp hz with h | h
    · exact hk h
    · linarith
  have hV : ∀ W : Set (ℝ × ℝ), IsOpen W → W.Nonempty → ∀ (F : ℝ × ℝ → ℝ) (k : ℤ) (m c : ℝ),
      (∀ p, F p = m * p.1 + (2 * (k : ℝ) + 1) * p.2 + c) → (∀ p ∈ W, F p = 0) → False := by
    intro W hW hne F k m c hF h0
    obtain ⟨p, hp⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p hp
    have hp' : ((p.1, p.2 + ε / 2) : ℝ × ℝ) ∈ W := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · show |p.1 - p.1| < ε
        rw [sub_self, abs_zero]
        exact hε
      · show |p.2 + ε / 2 - p.2| < ε
        rw [abs_lt]
        constructor <;> linarith
    have e1 := hF p
    have e2 : F (p.1, p.2 + ε / 2) = m * p.1 + (2 * (k : ℝ) + 1) * (p.2 + ε / 2) + c := hF _
    rw [h0 p hp] at e1
    rw [h0 _ hp'] at e2
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by
      have : (2 * k + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hz : (2 * (k : ℝ) + 1) * ε = 0 := by linear_combination 2 * e1 - 2 * e2
    rcases mul_eq_zero.mp hz with h | h
    · exact hk h
    · linarith
  intro X Y hX hY
  obtain ⟨g1, h1, hg1, hh1, hX⟩ := hX
  obtain ⟨g2, h2, hg2, hh2, hY⟩ := hY
  by_contra hne
  have hV0 : (interior (OMA.S_mo_390331.sectionGraph X Y)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨W1, o1, n1, s1, q1, e1⟩ := hpoly g1 hg1 _ isOpen_interior hV0
  obtain ⟨W2, o2, n2, s2, q2, e2⟩ := hpoly h1 hh1 W1 o1 n1
  obtain ⟨W3, o3, n3, s3, q3, e3⟩ := hpoly g2 hg2 W2 o2 n2
  obtain ⟨W4, o4, n4, s4, q4, e4⟩ := hpoly h2 hh2 W3 o3 n3
  have hmem : ∀ p ∈ W4, (p.1 + 2 * X p = p.2 + 2 * Y p ∧ p.1 + 2 * X p ≤ 0) ∨
      (p.1 + 2 * X p = 0 ∧ 0 ≤ p.2 + 2 * Y p) ∨ (p.2 + 2 * Y p = 0 ∧ 0 ≤ p.1 + 2 * X p) := by
    intro p hp
    have hg : p ∈ OMA.S_mo_390331.sectionGraph X Y := interior_subset (s1 (s2 (s3 (s4 hp))))
    exact hg
  obtain ⟨A, hA, cA⟩ : ∃ A : ℝ × ℝ → ℝ, (∀ p, A p = p.1 + 2 * ((q1.i : ℝ) * p.1 + (q1.j : ℝ) * p.2
      + q1.c - ((q2.i : ℝ) * p.1 + (q2.j : ℝ) * p.2 + q2.c))) ∧ Continuous A :=
    ⟨_, fun _ => rfl, by fun_prop⟩
  obtain ⟨B, hB, cB⟩ : ∃ B : ℝ × ℝ → ℝ, (∀ p, B p = p.2 + 2 * ((q3.i : ℝ) * p.1 + (q3.j : ℝ) * p.2
      + q3.c - ((q4.i : ℝ) * p.1 + (q4.j : ℝ) * p.2 + q4.c))) ∧ Continuous B :=
    ⟨_, fun _ => rfl, by fun_prop⟩
  have hXA : ∀ p ∈ W4, p.1 + 2 * X p = A p := by
    intro p hp
    have f1 := e1 p (s2 (s3 (s4 hp)))
    have f2 := e2 p (s3 (s4 hp))
    rw [hA, hX p]
    linarith
  have hYB : ∀ p ∈ W4, p.2 + 2 * Y p = B p := by
    intro p hp
    have f3 := e3 p (s4 hp)
    have f4 := e4 p hp
    rw [hB, hY p]
    linarith
  obtain ⟨W5, o5, n5, -, h5⟩ := h2s W4 ({p | A p = B p} ∪ {p | A p = 0}) {p | B p = 0} o4 n4
    (isClosed_eq cB continuous_const) (by
      intro p hp
      have h := hmem p hp
      rw [hXA p hp, hYB p hp] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
  rcases h5 with h5 | h5
  · obtain ⟨W6, o6, n6, -, h6⟩ := h2s W5 {p | A p = B p} {p | A p = 0} o5 n5
      (isClosed_eq cA continuous_const) h5
    rcases h6 with h6 | h6
    · exact hH W6 o6 n6 (fun p => A p - B p) (q1.i - q2.i - q3.i + q4.i)
        (2 * ((q1.j : ℝ) - q2.j) - 1 - 2 * ((q3.j : ℝ) - q4.j)) (2 * (q1.c - q2.c) - 2 * (q3.c - q4.c))
        (by
          intro p
          show A p - B p = _
          rw [hA, hB]
          push_cast
          ring)
        (fun p hp => sub_eq_zero.mpr (h6 hp))
    · exact hH W6 o6 n6 A (q1.i - q2.i) (2 * ((q1.j : ℝ) - q2.j)) (2 * (q1.c - q2.c))
        (by
          intro p
          rw [hA]
          push_cast
          ring)
        (fun p hp => h6 hp)
  · exact hV W5 o5 n5 B (q3.j - q4.j) (2 * ((q3.i : ℝ) - q4.i)) (2 * (q3.c - q4.c))
      (by
        intro p
        rw [hB]
        push_cast
        ring)
      (fun p hp => h5 hp)
