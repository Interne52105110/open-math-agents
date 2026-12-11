import OMAStatements.S_mo_203236
import Mathlib

/-!
The three maps are smooth (an open inclusion and two constants). A smooth map f on the
line that is constant on the punctured line is constant by continuity (the punctured line
is dense and the target is Hausdorff), so it factors uniquely through the one-point space.
On the diffeological side every map into the two-point space with all plots is smooth, and
the indicator of the origin is constant on the punctured line but not constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  refine ⟨⟨contMDiff_subtype_val, contMDiff_const, contMDiff_const⟩, ?_, ?_⟩
  · intro E _ _ _ Y _ _ _ _ f hf hconst
    have hc : Continuous f := hf.continuous
    have hcl : IsClosed (f ⁻¹' {f 1}) := isClosed_singleton.preimage hc
    have hsub : ({0}ᶜ : Set ℝ) ⊆ f ⁻¹' {f 1} := fun x hx => hconst ⟨x, hx⟩
    have hd : closure ({0}ᶜ : Set ℝ) = Set.univ := (dense_compl_singleton (0 : ℝ)).closure_eq
    have hall : ∀ x, f x = f 1 := by
      intro x
      have hx : x ∈ closure ({0}ᶜ : Set ℝ) := by
        rw [hd]
        exact Set.mem_univ x
      exact closure_minimal hsub hcl hx
    refine ⟨fun _ => f 1, ⟨contMDiff_const, fun x => hall x⟩, ?_⟩
    rintro g ⟨-, hg⟩
    funext y
    have hy : y = 0 := by
      ext i
      exact i.elim0
    rw [hy]
    exact (hg 1).symm
  · refine ⟨fun x => decide (x = 0), fun _ _ _ => Set.mem_univ _, ?_, ?_⟩
    · intro u
      have hu : (u : ℝ) ≠ 0 := u.2
      simp [hu]
    · rintro ⟨g, hg⟩
      have a : decide ((0 : ℝ) = 0) = g 0 := hg 0
      have b : decide ((1 : ℝ) = 0) = g 0 := hg 1
      rw [← a] at b
      simp at b
