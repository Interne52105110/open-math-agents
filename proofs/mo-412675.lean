import OMAStatements.S_mo_412675
import Mathlib

/-!
Use two disjoint translates of the unit interval. Changing one sign
preserves the image and changes the integral of the constant form from two to zero.
-/

open OMA.S_mo_412675 Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) := by
  intro h
  let c : ℤ → Chain := fun a => [(1, fun t => t), (a, fun t => t + 2)]
  have hd : Disjoint ((fun t : ℝ => t) '' cube) ((fun t : ℝ => t + 2) '' cube) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    linarith [hx.2, hy.1]
  have ok (a : ℤ) (ha : a = 1 ∨ a = -1) : admissible (c a) := by
    constructor
    · intro p hp
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Or.inl rfl, contDiff_id.contDiffOn, IsEmbedding.subtypeVal, by simp⟩
      · refine ⟨ha, (contDiff_id.add contDiff_const).contDiffOn, ?_, ?_⟩
        · exact (Homeomorph.addRight (2 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal
        · simp
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) .nil)
      intro b hb
      rw [List.mem_singleton] at hb
      subst b
      exact ⟨hd.mono (Set.image_mono Set.Ioo_subset_Icc_self)
        (Set.image_mono Set.Ioo_subset_Icc_self), Or.inl hd⟩
  have eq : imageSet (c 1) = imageSet (c (-1)) := by
    ext x
    simp [imageSet, c]
  obtain ⟨ε, _, he⟩ := h _ _ (ok 1 (.inl rfl)) (ok (-1) (.inr rfl)) eq
  have e := he (fun _ => 1) contDiff_const
  norm_num [chainIntegral, c] at e
