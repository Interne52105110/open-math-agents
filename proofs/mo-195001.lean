import OMAStatements.S_mo_195001
import Mathlib

/-!
The map wind is additive, so wind (-t) = -(wind t). Equal or opposite images force
s = t or s = -t by cancelling the first coordinate inside the second one. A fixed point
of negation gives 2(k(2t)+t) = 0 and 4t = 0, hence 2t = 0. The continuant satisfies
continuant n = n + 1 by a two-step induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  have hc : ∀ n : ℕ, OMA.S_mo_195001.continuant n = (n : ℤ) + 1 ∧
      OMA.S_mo_195001.continuant (n + 1) = (n : ℤ) + 2 := by
    intro n
    induction n with
    | zero => constructor <;> simp [OMA.S_mo_195001.continuant]
    | succ n ih =>
      refine ⟨by rw [ih.2]; omega, ?_⟩
      show OMA.S_mo_195001.continuant (n + 2) = _
      rw [OMA.S_mo_195001.continuant, ih.2, ih.1]
      omega
  refine ⟨?_, ?_⟩
  · intro T _
    have hneg : ∀ t : T, OMA.S_mo_195001.wind k (-t) =
        (-(OMA.S_mo_195001.wind k t).1, -(OMA.S_mo_195001.wind k t).2) := by
      intro t
      simp only [OMA.S_mo_195001.wind]
      rw [← neg_add, smul_neg, ← neg_add]
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      unfold OMA.S_mo_195001.same
      constructor
      · rintro (h | h)
        · simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1] at h2
          exact Or.inl (add_left_cancel h2)
        · simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1, smul_neg, neg_add] at h2
          exact Or.inr (add_left_cancel h2)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (hneg t)
    · intro t
      constructor
      · intro h
        simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have e1 : t + t + (t + t) = 0 := add_eq_zero_iff_eq_neg.mpr h1
        have e2 : k • (t + t) + t + (k • (t + t) + t) = 0 := add_eq_zero_iff_eq_neg.mpr h2
        calc t + t = k • (t + t + (t + t)) + (t + t) := by rw [e1, smul_zero, zero_add]
          _ = k • (t + t) + k • (t + t) + (t + t) := by rw [← smul_add]
          _ = k • (t + t) + t + (k • (t + t) + t) := by generalize k • (t + t) = X; abel
          _ = 0 := e2
      · intro h
        have ht : -t = t := by rw [neg_eq_iff_add_eq_zero]; exact h
        simp only [OMA.S_mo_195001.wind]
        rw [h, neg_zero, smul_zero, zero_add, ht]
    · intro H hH p
      constructor
      · rintro ⟨t, -, hp⟩
        unfold OMA.S_mo_195001.same at hp
        rcases hp with hp | hp
        · exact ⟨t, hp⟩
        · exact ⟨-t, by rw [hp, hneg]⟩
      · rintro ⟨t, rfl⟩
        rcases hH t with h | h
        · exact ⟨t, h, Or.inl rfl⟩
        · exact ⟨-t, h, Or.inr (by rw [hneg, neg_neg, neg_neg])⟩
  · have h1 := (hc (2 * k)).1
    constructor <;> omega
