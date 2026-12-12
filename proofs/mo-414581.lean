import OMAStatements.S_mo_414581
import Mathlib

/-!
Separate two points using a function of one coordinate and a constant in the other, then apply Stone–Weierstrass.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y h
  have gen (f g : C(D, ℝ)) :
      f.comp ContinuousMap.fst * g.comp ContinuousMap.snd ∈ OMA.S_mo_414581.separableSubalgebra D :=
    Algebra.subset_adjoin ⟨f, g, rfl⟩
  by_cases e : x.1 = y.1
  · obtain ⟨g, hg, ne⟩ := separatesPoints_continuous_of_t35Space
      (show x.2 ≠ y.2 from fun a => h (Prod.ext e a))
    exact ⟨_, ⟨_, gen 1 ⟨g, hg⟩, rfl⟩, by simpa using ne⟩
  · obtain ⟨f, hf, ne⟩ := separatesPoints_continuous_of_t35Space e
    exact ⟨_, ⟨_, gen ⟨f, hf⟩ 1, rfl⟩, by simpa using ne⟩
