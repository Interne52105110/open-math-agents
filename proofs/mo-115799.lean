import OMAStatements.S_mo_115799
import Mathlib

/-!
The decidable test `validCandidate` is equivalent to the predicate `good`: the unique-existence
test for terminal objects matches `IsTerminal`, and the unique factorization property matches
`IsLimit` of the binary fan. The list lemmas `List.find?_some` and `List.find?_eq_none` then give
both parts, using that every candidate belongs to the list.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates hall
  have hT : ∀ A : C, OMA.S_mo_115799.terminalTest A ↔ Nonempty (IsTerminal A) := by
    intro A
    constructor
    · intro h
      exact ⟨IsTerminal.ofUniqueHom (fun Y => (h Y).exists.choose)
        (fun Y m => (h Y).unique trivial trivial)⟩
    · rintro ⟨t⟩ Y
      exact ⟨t.from Y, trivial, fun m _ => t.hom_ext m _⟩
  have hP : ∀ {A B : C} (p1 : X ⟶ A) (p2 : X ⟶ B),
      (∀ (Z : C) (a : Z ⟶ A) (b : Z ⟶ B), ∃! m : Z ⟶ X, m ≫ p1 = a ∧ m ≫ p2 = b) ↔
        Nonempty (IsLimit (BinaryFan.mk p1 p2)) := by
    intro A B p1 p2
    constructor
    · intro h
      exact ⟨BinaryFan.IsLimit.mk _ (fun a b => (h _ a b).exists.choose)
        (fun a b => (h _ a b).exists.choose_spec.1)
        (fun a b => (h _ a b).exists.choose_spec.2)
        (fun a b _ h1 h2 => (h _ a b).unique ⟨h1, h2⟩ (h _ a b).exists.choose_spec)⟩
    · rintro ⟨hl⟩ Z a b
      obtain ⟨l, hl1, hl2⟩ := BinaryFan.IsLimit.lift' hl a b
      refine ⟨l, ⟨hl1, hl2⟩, fun m hm => ?_⟩
      apply BinaryFan.IsLimit.hom_ext hl
      · exact hm.1.trans hl1.symm
      · exact hm.2.trans hl2.symm
  have hV : ∀ c : OMA.S_mo_115799.ProductCandidate X, OMA.S_mo_115799.validCandidate c ↔
      (¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2))) := by
    intro c
    exact and_congr (not_congr (hT _)) (and_congr (not_congr (hT _)) (hP _ _))
  intro good
  unfold OMA.S_mo_115799.factorSearch
  refine ⟨fun c hc => ?_, ?_⟩
  · have h1 := List.find?_some hc
    exact (hV c).mp (of_decide_eq_true h1)
  constructor
  · intro h ⟨c, hc⟩
    have h2 := List.find?_eq_none.mp h c (hall c)
    exact h2 (decide_eq_true ((hV c).mpr hc))
  · intro h
    exact List.find?_eq_none.mpr fun c _ hc => h ⟨c, (hV c).mp (of_decide_eq_true hc)⟩
