import OMAStatements.S_mo_417221
import Mathlib

/-!
Inserting a Dyck word `x` (here the nested inner word) anywhere in a list preserves and reflects
the Dyck property: `b ++ x ++ a` is a Dyck word iff `b ++ a` is one (prefix counts are compared
case by case). Hence a marked pair is the same as a Dyck word `b ++ a` of semilength `n`, a gap
position `b.length` in `0, ..., 2n`, and the inner word of semilength `m`. The count follows from
`DyckWord.card_dyckWord_semilength_eq_catalan`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417221.main := by
  intro n m
  have hc : ∀ (c : DyckStep) (l1 l2 : List DyckStep) (i : ℕ),
      List.count c (List.take i (l1 ++ l2)) =
        List.count c (List.take i l1) + List.count c (List.take (i - l1.length) l2) := by
    intro c l1 l2 i
    rw [List.take_append, List.count_append]
  have h0 : ∀ (c : DyckStep) (l : List DyckStep) (j : ℕ), j = 0 →
      List.count c (List.take j l) = 0 := by
    rintro c l j rfl
    simp
  have hfull : ∀ (c : DyckStep) (l : List DyckStep) (j : ℕ), l.length ≤ j →
      List.count c (List.take j l) = List.count c l := by
    intro c l j h
    rw [List.take_of_length_le h]
  have hL1 : ∀ (b a : List DyckStep) (x : DyckWord),
      (∃ w : DyckWord, w.toList = b ++ x.toList ++ a) → ∃ w : DyckWord, w.toList = b ++ a := by
    rintro b a x ⟨w, hw⟩
    have hx := x.count_U_eq_count_D
    have hw1 := w.count_U_eq_count_D
    rw [hw] at hw1
    simp only [List.count_append] at hw1
    refine ⟨⟨b ++ a, ?_, ?_⟩, rfl⟩
    · simp only [List.count_append]
      omega
    · intro i
      by_cases hi : i ≤ b.length
      · have e := w.count_D_le_count_U i
        rw [hw] at e
        simp (disch := omega) only [hc, List.length_append, h0] at e ⊢
        omega
      · have e := w.count_D_le_count_U (i + x.toList.length)
        rw [hw] at e
        simp (disch := omega) only [hc, List.length_append, hfull] at e ⊢
        rw [show i + x.toList.length - (b.length + x.toList.length) = i - b.length by omega] at e
        omega
  have hL2 : ∀ (b a : List DyckStep) (x : DyckWord),
      (∃ w : DyckWord, w.toList = b ++ a) → ∃ w : DyckWord, w.toList = b ++ x.toList ++ a := by
    rintro b a x ⟨w, hw⟩
    have hx := x.count_U_eq_count_D
    have hw1 := w.count_U_eq_count_D
    rw [hw] at hw1
    simp only [List.count_append] at hw1
    refine ⟨⟨b ++ x.toList ++ a, ?_, ?_⟩, rfl⟩
    · simp only [List.count_append]
      omega
    · intro i
      by_cases hi : i ≤ b.length
      · have e := w.count_D_le_count_U i
        rw [hw] at e
        simp (disch := omega) only [hc, List.length_append, h0] at e ⊢
        omega
      · by_cases hi2 : i ≤ b.length + x.toList.length
        · have e := w.count_D_le_count_U b.length
          rw [hw] at e
          have px := x.count_D_le_count_U (i - b.length)
          simp (disch := omega) only [hc, List.length_append, h0, hfull] at e ⊢
          omega
        · have e := w.count_D_le_count_U (i - x.toList.length)
          rw [hw] at e
          simp (disch := omega) only [hc, List.length_append, hfull] at e ⊢
          rw [show i - x.toList.length - b.length = i - (b.length + x.toList.length) by omega] at e
          omega
  have hext : ∀ M1 M2 : OMA.S_mo_417221.Marked n m, M1.before = M2.before →
      M1.inside = M2.inside → M1.after = M2.after → M1 = M2 := by
    rintro ⟨b1, v1, a1, _, _⟩ ⟨b2, v2, a2, _, _⟩ h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  have key : Nat.card (OMA.S_mo_417221.Marked n m) =
      Nat.card (({p : DyckWord // p.semilength = n} × Fin (2 * n + 1)) ×
        {v : DyckWord // v.semilength = m}) := by
    refine Nat.card_congr
      { toFun := fun M => ((⟨(hL1 M.before M.after M.inside.val.nest M.valid).choose, by
            have h1 := (hL1 M.before M.after M.inside.val.nest M.valid).choose_spec
            have h2 :=
              (hL1 M.before M.after M.inside.val.nest M.valid).choose.two_mul_semilength_eq_length
            rw [h1, List.length_append, M.length_outside] at h2
            omega⟩, ⟨M.before.length, by have := M.length_outside; omega⟩), M.inside)
        invFun := fun T => ⟨T.1.1.val.toList.take T.1.2.val, T.2,
            T.1.1.val.toList.drop T.1.2.val,
            hL2 _ _ _ ⟨T.1.1.val, (List.take_append_drop _ _).symm⟩, by
            have h := T.1.1.val.two_mul_semilength_eq_length
            rw [T.1.1.property] at h
            have := T.1.2.isLt
            simp only [List.length_take, List.length_drop]
            omega⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro M
      apply hext
      · dsimp only
        rw [(hL1 M.before M.after M.inside.val.nest M.valid).choose_spec]
        simp
      · rfl
      · dsimp only
        rw [(hL1 M.before M.after M.inside.val.nest M.valid).choose_spec]
        simp
    · rintro ⟨⟨⟨p, hp⟩, ⟨k, hk⟩⟩, ⟨v, hv⟩⟩
      have hlen := p.two_mul_semilength_eq_length
      refine Prod.ext (Prod.ext (Subtype.ext (DyckWord.ext ?_)) (Fin.ext ?_)) rfl
      · dsimp only
        rw [(hL1 (p.toList.take k) (p.toList.drop k) v.nest
          (hL2 _ _ _ ⟨p, (List.take_append_drop _ _).symm⟩)).choose_spec, List.take_append_drop]
      · dsimp only
        rw [List.length_take]
        omega
  rw [key, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    DyckWord.card_dyckWord_semilength_eq_catalan, DyckWord.card_dyckWord_semilength_eq_catalan]
  ring
