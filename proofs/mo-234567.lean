import OMAStatements.S_mo_234567
import Mathlib

/-!
The covering sieves are exactly those satisfying `Covers`. The top sieve covers via the identity;
pullback stability uses the intersection of a patch with the covering patch (relatively open in the
earlier stage thanks to monotonicity of `D`); transitivity composes the two witnesses.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hD _
  refine ⟨{ sieves := fun A => {S | OMA.S_mo_234567.Covers A S}
            top_mem' := ?_
            pullback_stable' := ?_
            transitive' := ?_ }, fun A S => Iff.rfl⟩
  · intro A x hx
    exact ⟨A, 𝟙 A, rfl, hx, trivial⟩
  · intro A B' S f hS x hx
    have hf : B'.stage ≤ A.stage ∧ B'.carrier ⊆ A.carrier := leOfHom f
    obtain ⟨B, g, hB, hxB, hg⟩ := hS x (hf.2 hx)
    obtain ⟨O', hO', hc'⟩ := B'.relOpen
    obtain ⟨OB, hOB, hcB⟩ := B.relOpen
    have hDs : D B'.stage ⊆ D B.stage := by
      rw [hB]
      exact hD hf.1
    let Cp : OMA.S_mo_234567.Patch D :=
      ⟨B'.stage, B'.carrier ∩ B.carrier, ⟨O' ∩ OB, hO'.inter hOB, by
        rw [hc', hcB]
        ext y
        constructor
        · rintro ⟨⟨h1, h2⟩, -, h3⟩
          exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, hDs h1, h3⟩⟩⟩
    have hle1 : Cp ≤ B' :=
      show Cp.stage ≤ B'.stage ∧ Cp.carrier ⊆ B'.carrier from ⟨le_rfl, Set.inter_subset_left⟩
    have hle2 : Cp ≤ B :=
      show Cp.stage ≤ B.stage ∧ Cp.carrier ⊆ B.carrier from
        ⟨hf.1.trans hB.ge, Set.inter_subset_right⟩
    refine ⟨Cp, homOfLE hle1, rfl, ⟨hx, hxB⟩, ?_⟩
    show S.arrows (homOfLE hle1 ≫ f)
    have he : homOfLE hle1 ≫ f = homOfLE hle2 ≫ g := Subsingleton.elim _ _
    rw [he]
    exact S.downward_closed hg _
  · intro A S hS R hR x hx
    obtain ⟨B, g, hB, hxB, hg⟩ := hS x hx
    obtain ⟨C', h, hC, hxC, hh⟩ := hR hg x hxB
    exact ⟨C', h ≫ g, hC.trans hB, hxC, hh⟩
