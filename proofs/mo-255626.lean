import OMAStatements.S_mo_255626
import Mathlib

/-!
Induct on the closure. Exactness bounds the support by a union of two finite sets.
Restricting the last map to its range gives finite generation in each degree.
-/

open OMA.S_mo_255626 in
theorem OMA.solution : type_of% @OMA.S_mo_255626.main := by
  intro C k _ _ _ _ _ _ _ H S E hS hE h
  let _ : ∀ X n, AddCommGroup (H.obj X n) := H.addCommGroup
  let _ : ∀ X n, Module k (H.obj X n) := H.module
  apply hE
  clear hE
  induction h with
  | zero =>
    constructor
    · apply Set.finite_empty.subset
      intro n hn
      exact not_nontrivial_iff_subsingleton.mpr (H.zero_subsingleton n) hn
    · intro n
      have := H.zero_subsingleton n
      infer_instance
  | gen => exact hS
  | @iso X Y e _ ih =>
    obtain ⟨e⟩ := e
    constructor
    · apply ih.1.subset
      intro n hn
      have : Nontrivial (H.obj Y n) := hn
      exact (H.iso_equiv e n).symm.injective.nontrivial
    · intro n
      have : Module.Finite k (H.obj X n) := ih.2 n
      exact Module.Finite.equiv (H.iso_equiv e n)
  | @shift X m _ ih =>
    constructor
    · apply (ih.1.image (fun i => i + m)).subset
      intro n hn
      refine ⟨n - m, ?_, sub_add_cancel _ _⟩
      have : Nontrivial (H.obj (CategoryTheory.shiftFunctor C m |>.obj X) n) := hn
      exact (H.shift_equiv X m n).injective.nontrivial
    · intro n
      have : Module.Finite k (H.obj X (n - m)) := ih.2 _
      exact Module.Finite.equiv (H.shift_equiv X m n).symm
  | cofiber T ht _ _ ha hb =>
    constructor
    · apply (hb.1.union (ha.1.image (fun i => i + 1))).subset
      intro n hn
      by_cases h : Nontrivial (H.obj T.obj₂ n)
      · exact Or.inl h
      refine Or.inr ⟨n - 1, ?_, sub_add_cancel _ _⟩
      change Nontrivial (H.obj T.obj₁ (n - 1))
      by_contra h'
      have := not_nontrivial_iff_subsingleton.mp h
      have := not_nontrivial_iff_subsingleton.mp h'
      obtain ⟨f, g, hg⟩ := H.triangle_exact T ht n
      have hz (x : H.obj T.obj₃ n) : x = 0 := by
        have hx : x ∈ LinearMap.ker g := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
        rw [hg] at hx
        obtain ⟨y, rfl⟩ := hx
        rw [Subsingleton.elim y 0, map_zero]
      obtain ⟨x, y, hxy⟩ := (show Nontrivial (H.obj T.obj₃ n) from hn)
      exact hxy ((hz x).trans (hz y).symm)
    · intro n
      have : Module.Finite k (H.obj T.obj₂ n) := hb.2 n
      have : Module.Finite k (H.obj T.obj₁ (n - 1)) := ha.2 _
      obtain ⟨f, g, hg⟩ := H.triangle_exact T ht n
      apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict) _ (by
        rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩)
      rw [LinearMap.exact_iff, ← hg]
      ext x
      simp [LinearMap.mem_ker]
