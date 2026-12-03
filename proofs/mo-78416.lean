import OMAStatements.S_mo_78416
import Mathlib

/-!
Pure linear algebra. The Gram determinant is nonzero iff the coordinate vectors are linearly
independent, iff the orbit points are (coordinates is a linear equivalence). An independent family
of n * n = finrank orbit points spans everything; conversely a spanning set contains a basis of
size finrank = n * n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  intro n G _ _ _ _ ρ _ _ P _ _ _
  have hfin : Module.finrank ℂ (OMA.S_mo_78416.Square n) = n * n := by
    simp [OMA.S_mo_78416.Square, Module.finrank_matrix]
  have key : ∀ g : Fin (n * n) → G,
      (Matrix.gram ℂ (fun i => OMA.S_mo_78416.coordinates n
        (OMA.S_mo_78416.orbit ρ P (g i)))).det ≠ 0 ↔
      LinearIndependent ℂ (fun i => OMA.S_mo_78416.orbit ρ P (g i)) := by
    intro g
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent]
    exact LinearMap.linearIndependent_iff (OMA.S_mo_78416.coordinates n).toLinearMap
      (OMA.S_mo_78416.coordinates n).ker
  constructor
  · intro hspan
    have hN : Module.finrank ℂ
        (Submodule.span ℂ (Set.range (OMA.S_mo_78416.orbit ρ P))) = n * n := by
      rw [hspan, finrank_top, hfin]
    obtain ⟨w, hw1, -, hw3⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (OMA.S_mo_78416.orbit ρ P))
    have hmem : ∀ i : Fin (n * n), ∃ x : G,
        OMA.S_mo_78416.orbit ρ P x = w (Fin.cast hN.symm i) := fun i => hw1 _
    choose g hg using hmem
    refine ⟨g, (key g).mpr ?_⟩
    have hfun : (fun i => OMA.S_mo_78416.orbit ρ P (g i)) = w ∘ Fin.cast hN.symm :=
      funext hg
    rw [hfun]
    exact hw3.comp _ (Fin.cast_injective _)
  · rintro ⟨g, hg⟩
    have hli := (key g).mp hg
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
    refine eq_top_iff.mpr ?_
    rw [← htop]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, rfl⟩
