import OMAStatements.S_mo_321231
import Mathlib

/-!
The statement is false. Take Q the nondegenerate rational intervals ordered by inclusion,
encoded as pairs (u, v) with 0 < u + v (the interval [-u, v]) under the product order.
Every element of Q has two halves with no common lower bound. There is no element of
Inv Unit Q: the regular sets dn (Iic s) are sent to sets of Unit, i.e. to empty or full;
two incompatible halves cannot both be sent to the full set (their meet is empty), so
below every s there is s' sent to the empty set; these dn (Iic s') cover Q densely, so
the join clause sends the top element to the empty set, against the top clause.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F, -, -⟩
  have D1 : ∀ (P' : Type) [PartialOrder P'], OMA.S_mo_321231.dn (∅ : Set P') = ∅ := by
    intro P' _
    ext p
    constructor
    · intro h
      obtain ⟨r, -, hr⟩ := h p le_rfl
      exact hr.elim
    · intro h
      exact h.elim
  have D2 : ∀ (P' : Type) [PartialOrder P'],
      OMA.S_mo_321231.dn (Set.univ : Set P') = Set.univ := by
    intro P' _
    ext p
    constructor
    · intro _
      trivial
    · intro _ q _
      exact ⟨q, le_rfl, trivial⟩
  have D3 : ∀ (P' : Type) [PartialOrder P'] (U : Set P'),
      OMA.S_mo_321231.dn (OMA.S_mo_321231.dn U) = OMA.S_mo_321231.dn U := by
    intro P' _ U
    ext p
    constructor
    · intro h q hq
      obtain ⟨r, hrq, hr⟩ := h q hq
      obtain ⟨r', hr'r, hr'⟩ := hr r le_rfl
      exact ⟨r', hr'r.trans hrq, hr'⟩
    · intro h q hq
      exact ⟨q, le_rfl, fun q' hq' => h q' (hq'.trans hq)⟩
  have D4 : ∀ (P' : Type) [PartialOrder P'] (s : P'), s ∈ OMA.S_mo_321231.dn (Set.Iic s) := by
    intro P' _ s q hq
    exact ⟨q, le_rfl, hq⟩
  have D5 : ∀ (P' : Type) [PartialOrder P'] (a b : P'), (∀ r, r ≤ a → r ≤ b → False) →
      OMA.S_mo_321231.dn (Set.Iic a) ∩ OMA.S_mo_321231.dn (Set.Iic b) = ∅ := by
    intro P' _ a b hab
    ext x
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨r, hrx, hra⟩ := ha x le_rfl
      obtain ⟨r', hr'r, hr'b⟩ := hb r hrx
      exact (hab r' (hr'r.trans hra) hr'b).elim
    · intro h
      exact h.elim
  have P1 : ∀ A : Set Unit, A ≠ Set.univ → A = ∅ := by
    intro A hA
    ext x
    constructor
    · intro hx
      exact (hA (Set.eq_univ_of_forall fun y => by cases y; cases x; exact hx)).elim
    · intro h
      exact h.elim
  have key : ∀ (Q : Type) [PartialOrder Q],
      (∀ s : Q, ∃ s0 s1 : Q, s0 ≤ s ∧ s1 ≤ s ∧ ∀ r : Q, r ≤ s0 → r ≤ s1 → False) →
      Q → False := by
    intro Q _ Q1 q0
    obtain ⟨T, Itop, Imeet, Ijoin⟩ := F (⟨fun _ => q0, fun _ _ _ => le_rfl⟩ : Unit →o Q)
    obtain ⟨V, hV⟩ : ∃ V : Q → OMA.S_mo_321231.Reg Q,
        ∀ s, (V s).val = OMA.S_mo_321231.dn (Set.Iic s) :=
      ⟨fun s => (Subtype.mk _ (D3 Q (Set.Iic s)) : OMA.S_mo_321231.Reg Q), fun _ => rfl⟩
    obtain ⟨E, hE0⟩ : ∃ E : OMA.S_mo_321231.Reg Q, E.val = ∅ :=
      ⟨(Subtype.mk _ (D1 Q) : OMA.S_mo_321231.Reg Q), rfl⟩
    obtain ⟨Tp, hTp⟩ : ∃ W : OMA.S_mo_321231.Reg Q, W.val = Set.univ :=
      ⟨(Subtype.mk _ (D2 Q) : OMA.S_mo_321231.Reg Q), rfl⟩
    have hE : (T E).val = ∅ := by
      have h := Ijoin ∅ E (by rw [hE0, Set.biUnion_empty, D1])
      rw [Set.biUnion_empty, D1] at h
      exact h
    have C1 : ∀ s : Q, ∃ s' ≤ s, (T (V s')).val ≠ Set.univ := by
      intro s
      obtain ⟨s0, s1, h0, h1, h01⟩ := Q1 s
      have hm := Imeet (V s0) (V s1) E (by rw [hE0, hV, hV, D5 Q s0 s1 h01])
      by_cases hs0 : (T (V s0)).val = Set.univ
      · refine ⟨s1, h1, fun hs1 => ?_⟩
        rw [hE, hs0, hs1, Set.univ_inter] at hm
        exact Set.empty_ne_univ hm
      · exact ⟨s0, h0, hs0⟩
    have C2 : Tp.val = OMA.S_mo_321231.dn
        (⋃ U ∈ {U : OMA.S_mo_321231.Reg Q | ∃ s, (T (V s)).val ≠ Set.univ ∧ U = V s}, U.val) := by
      rw [hTp]
      ext p
      constructor
      · intro _ q _
        obtain ⟨s', hs', hG⟩ := C1 q
        exact ⟨s', hs', Set.mem_biUnion
          (show V s' ∈ {U : OMA.S_mo_321231.Reg Q | ∃ s, (T (V s)).val ≠ Set.univ ∧ U = V s}
            from ⟨s', hG, rfl⟩) (by rw [hV]; exact D4 Q s')⟩
      · intro _
        trivial
    have hJ := Ijoin _ Tp C2
    rw [Itop Tp hTp] at hJ
    have hU : (⋃ U ∈ {U : OMA.S_mo_321231.Reg Q | ∃ s, (T (V s)).val ≠ Set.univ ∧ U = V s},
        (T U).val) = ∅ := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨U, ⟨s, hs, rfl⟩, hxU⟩ := hx
        rw [P1 _ hs] at hxU
        exact hxU
      · intro h
        exact h.elim
    rw [hU, D1] at hJ
    exact Set.empty_ne_univ hJ.symm
  have Q1 : ∀ s : {p : ℚ × ℚ // 0 < p.1 + p.2}, ∃ s0 s1 : {p : ℚ × ℚ // 0 < p.1 + p.2},
      s0 ≤ s ∧ s1 ≤ s ∧ ∀ r : {p : ℚ × ℚ // 0 < p.1 + p.2}, r ≤ s0 → r ≤ s1 → False := by
    rintro ⟨⟨u, v⟩, h⟩
    have h' : 0 < u + v := h
    refine ⟨⟨(u, (v - u) / 2), by show 0 < u + (v - u) / 2; linarith⟩,
      ⟨(-((v - u) / 2), v), by show 0 < -((v - u) / 2) + v; linarith⟩, ?_, ?_, ?_⟩
    · show u ≤ u ∧ (v - u) / 2 ≤ v
      exact ⟨le_rfl, by linarith⟩
    · show -((v - u) / 2) ≤ u ∧ v ≤ v
      exact ⟨by linarith, le_rfl⟩
    · rintro ⟨⟨x, y⟩, hxy⟩ h0 h1
      have hxy' : 0 < x + y := hxy
      have h0' : x ≤ u ∧ y ≤ (v - u) / 2 := h0
      have h1' : x ≤ -((v - u) / 2) ∧ y ≤ v := h1
      linarith [h0'.2, h1'.1]
  exact key {p : ℚ × ℚ // 0 < p.1 + p.2} Q1 ⟨(1, 1), by norm_num⟩
