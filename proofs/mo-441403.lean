import OMAStatements.S_mo_441403
import Mathlib

/-!
Every surface returned by `visit` is among the ids (induction on the tree). Conversely, if a
surface of the tree meets the segment at a point `p`, then `p` lies in every enclosing box and
between `min (a i) (z i)` and `max (a i) (z i)`, so every enclosing box overlaps the segment and
the traversal reaches that surface.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441403.main := by
  intro α surf a z tree hv p
  have hsub : ∀ t : OMA.S_mo_441403.Tree α, ∀ s, s ∈ OMA.S_mo_441403.visit a z t →
      s ∈ OMA.S_mo_441403.ids t := by
    intro t
    induction t with
    | leaf _ =>
      intro s h
      exact h
    | node b l r ihl ihr =>
      intro s h
      simp only [OMA.S_mo_441403.visit] at h
      simp only [OMA.S_mo_441403.ids, List.mem_append]
      split_ifs at h
      · rcases List.mem_append.mp h with h' | h'
        · exact Or.inl (ihl s h')
        · exact Or.inr (ihr s h')
      · simp at h
  have hsup : ∀ t : OMA.S_mo_441403.Tree α, OMA.S_mo_441403.Valid surf t → ∀ s,
      s ∈ OMA.S_mo_441403.ids t → p ∈ surf s → OMA.S_mo_441403.along a z p →
      s ∈ OMA.S_mo_441403.visit a z t := by
    intro t
    induction t with
    | leaf _ =>
      intro _ s h _ _
      exact h
    | node b l r ihl ihr =>
      intro hvt s hs hps hal
      rw [OMA.S_mo_441403.Valid] at hvt
      obtain ⟨hbox, hvl, hvr⟩ := hvt
      rw [OMA.S_mo_441403.ids] at hs
      have hal' : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∀ i, p i = (1 - u) * a i + u * z i := hal
      obtain ⟨u, hu0, hu1, hp⟩ := hal'
      have ho : OMA.S_mo_441403.overlaps a z b := by
        unfold OMA.S_mo_441403.overlaps
        intro i
        have hb := hbox s hs p hps i
        have h1 := min_le_left (a i) (z i)
        have h2 := min_le_right (a i) (z i)
        have h3 := le_max_left (a i) (z i)
        have h4 := le_max_right (a i) (z i)
        constructor
        · nlinarith [hb.2, hp i, mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr h1),
            mul_nonneg hu0 (sub_nonneg.mpr h2)]
        · nlinarith [hb.1, hp i, mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr h3),
            mul_nonneg hu0 (sub_nonneg.mpr h4)]
      rw [OMA.S_mo_441403.visit, if_pos ho, List.mem_append]
      rcases List.mem_append.mp hs with h' | h'
      · exact Or.inl (ihl hvl s h' hps hal)
      · exact Or.inr (ihr hvr s h' hps hal)
  constructor
  · rintro ⟨s, hs, hps, hal⟩
    exact ⟨s, hsub tree s hs, hps, hal⟩
  · rintro ⟨s, hs, hps, hal⟩
    exact ⟨s, hsup tree hv s hs hps hal, hps, hal⟩
