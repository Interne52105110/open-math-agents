import OMAStatements.S_mo_295456
import Mathlib

/-!
Take the union of balls whose intersection with the connected set lies
in the closed set. This union and the open complement give a separation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_295456.main := by
  intro X _ I F hi hf h
  let U := ⋃ t ∈ I ∩ F, ⋃ r : ℝ, ⋃ (_ : ∀ s ∈ I, dist s t < r → s ∈ F), Metric.ball t r
  have ho : IsOpen U := by
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have he (x : X) (hx : x ∈ I) : x ∈ F ↔ x ∈ U := by
    constructor
    · intro hy
      obtain ⟨r, hr, hp⟩ := h x hx
      have hb : ∀ s ∈ I, dist s x < r → s ∈ F := fun s hs hd =>
        Classical.byContradiction fun hn => hp s hs hd hn hy
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨⟨hx, hy⟩,
        Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hb, Metric.mem_ball_self hr⟩⟩⟩⟩
    · intro hy
      simp only [U, Set.mem_iUnion] at hy
      obtain ⟨t, _, r, hb, hd⟩ := hy
      exact hb x hx hd
  have hall : (∃ x ∈ I, x ∈ F) → I ⊆ F := by
    rintro ⟨x, hx, hfx⟩ y hy
    by_contra hn
    have hc : I ⊆ U ∪ Fᶜ := fun t ht => or_iff_not_imp_right.mpr fun hnt =>
      (he t ht).mp (Classical.byContradiction hnt)
    obtain ⟨z, hz, hu, hnz⟩ := hi U Fᶜ ho hf.isOpen_compl hc
      ⟨x, hx, (he x hx).mp hfx⟩ ⟨y, hy, hn⟩
    exact hnz ((he z hz).mpr hu)
  have hd : (∃ s ∈ I, s ∉ F) → Disjoint F I := by
    rintro ⟨s, hs, hn⟩
    exact Set.disjoint_left.mpr fun x hx hxi => hn (hall ⟨x, hxi, hx⟩ hs)
  refine ⟨⟨U, ho, ?_⟩, ?_, hd, hall⟩
  · exact Set.ext fun x => ⟨fun h => ⟨(he x h.2).mp h.1, h.2⟩,
      fun h => ⟨(he x h.2).mpr h.1, h.2⟩⟩
  · by_cases hs : I ⊆ F
    · exact Or.inr hs
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mp (hd (Set.not_subset.mp hs)))
