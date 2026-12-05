import OMAStatements.S_mo_332592
import Mathlib

/-!
If x is in [0,1] and within ε of some y in [0,a], then x ≤ a+ε. Conversely for x in
[0, min 1 (a+ε)] the point y = min x a lies in [0,a] and is within ε of x. So the set is the
interval [0, min 1 (a+ε)], whose Lebesgue measure is min 1 (a+ε).
-/

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha _ _ E
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, y, ⟨_, hya⟩, hxy⟩
      refine ⟨h0, h1, ?_⟩
      have := (abs_le.1 hxy).2
      linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, h1⟩, min x a, ⟨le_min h0 ha, min_le_right _ _⟩, ?_⟩
      rw [abs_le]
      constructor
      · have := min_le_left x a
        linarith
      · rcases le_total x a with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h]
          linarith
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]
