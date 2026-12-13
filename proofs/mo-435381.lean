import OMAStatements.S_mo_435381
import Mathlib

/-!
For equal stems keep prescribed values and concatenate the two extensions elsewhere. Encode the finite stem to get countably many compatible classes.
-/

open OMA.S_mo_435381 in
theorem OMA.solution : type_of% @OMA.S_mo_435381.main := by
  classical
  have refl (c : Cond) : le c c := by
    refine ⟨Finset.Subset.refl _, fun σ => ⟨[], [], ?_⟩⟩
    simp
  have merge (a b : Cond) (h : a.stem = b.stem) :
      ∃ c : Cond, c.stem = a.stem ∧ le c a ∧ le c b := by
    let shift (σ : NonemptyStr) : NonemptyStr :=
      ⟨σ.val ++ (a.ext σ).val, by simp [σ.property]⟩
    let e (σ : NonemptyStr) : NonemptyStr :=
      if ∃ t, (σ,t) ∈ a.stem then a.ext σ else
        ⟨(a.ext σ).val ++ (b.ext (shift σ)).val, by simp [(a.ext σ).property]⟩
    let c : Cond := ⟨a.stem, e, by
      intro σ t ht
      simp only [e, if_pos (show ∃ u, (σ,u) ∈ a.stem from ⟨t, ht⟩)]
      exact a.extends_stem σ t ht⟩
    refine ⟨c, rfl, ⟨Finset.Subset.refl _, ?_⟩, ⟨h.symm.subset, ?_⟩⟩
    · intro σ
      by_cases hh : ∃ t, (σ,t) ∈ a.stem
      · refine ⟨[], [], ?_⟩
        simp [-Subtype.exists, c, e, hh]
      · refine ⟨[], (b.ext (shift σ)).val, ?_⟩
        simp [-Subtype.exists, c, e, hh]
    · intro σ
      by_cases hh : ∃ t, (σ,t) ∈ a.stem
      · obtain ⟨t, ht⟩ := hh
        refine ⟨[], [], ?_⟩
        simp [-Subtype.exists, c, e, show ∃ u, (σ,u) ∈ a.stem from ⟨t, ht⟩,
          a.extends_stem σ t ht, b.extends_stem σ t (h ▸ ht)]
      · refine ⟨(a.ext σ).val, [], ?_⟩
        simp [-Subtype.exists, c, e, hh, shift]
  refine ⟨refl, ?_, merge, ?_⟩
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, fun σ => ?_⟩
    obtain ⟨u, v, hu⟩ := hab.2 σ
    obtain ⟨w, z, hw⟩ := hbc.2 ⟨σ.val ++ u, by simp [σ.property]⟩
    refine ⟨u ++ w, z ++ v, ?_⟩
    rw [hu, hw]
    simp [List.append_assoc]
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Finset (NonemptyStr × NonemptyStr))
    refine ⟨fun c => f c.stem, fun a b he => ?_⟩
    obtain ⟨c, _, ha, hb⟩ := merge a b (hf he)
    exact ⟨c, ha, hb⟩
