import OMAStatements.S_mo_403700
import Mathlib

/-!
The map t is the inversion x to 1/x of the punctured line, sending an interval (l, r) on one side of 0
to (1/r, 1/l) on the same side. It is an involution, it preserves Inside and WayIn (intervals related
by Inside lie on the same side of 0, where inversion is antitone), and it swaps the roles of the two
pieces in the gluing axiom. So composing a model with t gives a model again.
-/

open OMA.S_mo_403700 in
theorem OMA.solution : type_of% @OMA.S_mo_403700.main := by
  have hle : ∀ a b : ℚ, a ≤ b → (0 < a ∨ b < 0) → b⁻¹ ≤ a⁻¹ := by
    intro a b hab h
    rcases h with h | h
    · exact inv_anti₀ h hab
    · exact (inv_le_inv_of_neg h (hab.trans_lt h)).2 hab
  have hlt : ∀ a b : ℚ, a < b → (0 < a ∨ b < 0) → b⁻¹ < a⁻¹ := by
    intro a b hab h
    rcases h with h | h
    · exact inv_strictAnti₀ h hab
    · exact (inv_lt_inv_of_neg h (hab.trans h)).2 hab
  have hex : ∃ t : I → I, ∀ i, (t i).l = i.r⁻¹ ∧ (t i).r = i.l⁻¹ :=
    ⟨fun i => ⟨i.r⁻¹, i.l⁻¹, hlt _ _ i.lt i.sep,
      i.sep.elim (fun h => Or.inl (inv_pos.2 (h.trans i.lt)))
        (fun h => Or.inr (inv_neg''.2 (i.lt.trans h)))⟩, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨t, ht⟩ := hex
  have hext : ∀ a b : I, a.l = b.l → a.r = b.r → a = b := by
    rintro ⟨al, ar, _, _⟩ ⟨bl, br, _, _⟩ h1 h2
    obtain rfl : al = bl := h1
    obtain rfl : ar = br := h2
    rfl
  have hinv : ∀ i, t (t i) = i := by
    intro i
    apply hext
    · rw [(ht _).1, (ht _).2, inv_inv]
    · rw [(ht _).2, (ht _).1, inv_inv]
  have hM : ∀ i j, Inside i j → Inside (t i) (t j) := by
    intro i j h
    obtain ⟨h1, h2⟩ := h
    show (t j).l ≤ (t i).l ∧ (t i).r ≤ (t j).r
    rw [(ht i).1, (ht i).2, (ht j).1, (ht j).2]
    rcases j.sep with hj | hj
    · exact ⟨hle _ _ h2 (Or.inl ((hj.trans_le h1).trans i.lt)), hle _ _ h1 (Or.inl hj)⟩
    · exact ⟨hle _ _ h2 (Or.inr hj), hle _ _ h1 (Or.inr ((i.lt.trans_le h2).trans hj))⟩
  have hW : ∀ i j, WayIn i j → WayIn (t i) (t j) := by
    intro i j h
    obtain ⟨h1, h2⟩ := h
    show (t j).l < (t i).l ∧ (t i).r < (t j).r
    rw [(ht i).1, (ht i).2, (ht j).1, (ht j).2]
    rcases j.sep with hj | hj
    · exact ⟨hlt _ _ h2 (Or.inl ((hj.trans h1).trans i.lt)), hlt _ _ h1 (Or.inl hj)⟩
    · exact ⟨hlt _ _ h2 (Or.inr hj), hlt _ _ h1 (Or.inr ((i.lt.trans h2).trans hj))⟩
  have hM' : ∀ k i, Inside k (t i) → Inside (t k) i := by
    intro k i h
    have := hM k (t i) h
    rwa [hinv] at this
  have hW' : ∀ k i, WayIn k (t i) → WayIn (t k) i := by
    intro k i h
    have := hW k (t i) h
    rwa [hinv] at this
  have hsurj : Function.Surjective t := fun i => ⟨t i, hinv i⟩
  refine ⟨t, ht, hinv, fun F _ m => ?_⟩
  refine ⟨⟨fun i => m.v (t i), ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact (hsurj.iSup_comp m.v).trans m.total
  · intro i j h
    exact m.mono _ _ (hM i j h)
  · intro i j
    show m.v (t i) ⊓ m.v (t j) ≤ ⨆ (k : I) (_ : Inside k i ∧ Inside k j), m.v (t k)
    refine (m.inter (t i) (t j)).trans (iSup₂_le fun k hk => ?_)
    refine le_iSup₂_of_le (t k) ⟨hM' k i hk.1, hM' k j hk.2⟩ ?_
    rw [hinv k]
  · intro i
    show m.v (t i) ≤ ⨆ (k : I) (_ : WayIn k i), m.v (t k)
    refine (m.round (t i)).trans (iSup₂_le fun k hk => ?_)
    refine le_iSup₂_of_le (t k) (hW' k i hk) ?_
    rw [hinv k]
  · intro i j k h1 h2 h3
    show m.v (t k) ≤ m.v (t i) ⊔ m.v (t j)
    rw [sup_comm]
    refine m.glue (t j) (t i) (t k) ?_ ?_ ?_
    · rw [(ht j).1, (ht k).1, h2]
    · rw [(ht i).2, (ht k).2, h1]
    · rw [(ht i).1, (ht j).2]
      refine hlt _ _ h3 ?_
      rcases k.sep with hk | hk
      · rcases j.sep with hj | hj
        · exact Or.inl hj
        · exfalso
          linarith [k.lt]
      · rcases i.sep with hi | hi
        · exfalso
          linarith [k.lt]
        · exact Or.inr hi
