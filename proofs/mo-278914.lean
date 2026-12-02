import OMAStatements.S_mo_278914
import Mathlib

/-!
A continuous map to the fork is a pair of disjoint open subsets, namely the loci where the
first, respectively the second, coordinate is true. Such a map factors through the left axis
exactly when the second open set is empty, and through the right axis exactly when the first
one is empty. So the factorisation condition says that two disjoint open sets cannot both be
nonempty, which together with nonemptiness is irreducibility of the whole space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · rintro ⟨⟨x0, -⟩, hpre⟩
    refine ⟨⟨x0⟩, fun g => ?_⟩
    have hc1 : Continuous fun x => (g x).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have hc2 : Continuous fun x => (g x).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    by_cases hV : ∃ x, (g x).1.2
    · obtain ⟨y, hy⟩ := hV
      have hU : ¬ ∃ x, (g x).1.1 := by
        rintro ⟨x, hx⟩
        obtain ⟨z, -, hz1, hz2⟩ := hpre {x | (g x).1.1} {x | (g x).1.2}
          (continuous_Prop.1 hc1) (continuous_Prop.1 hc2)
          ⟨x, Set.mem_univ x, hx⟩ ⟨y, Set.mem_univ y, hy⟩
        exact (g z).2 ⟨hz1, hz2⟩
      refine Or.inr ⟨⟨fun x => (g x).1.2, hc2⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Prod.ext
      · show False = (g x).1.1
        exact propext ⟨False.elim, fun h => hU ⟨x, h⟩⟩
      · rfl
    · refine Or.inl ⟨⟨fun x => (g x).1.1, hc1⟩, ?_⟩
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · show False = (g x).1.2
        exact propext ⟨False.elim, fun h => hV ⟨x, h⟩⟩
  · rintro ⟨⟨x0⟩, hg⟩
    refine ⟨⟨x0, Set.mem_univ x0⟩, ?_⟩
    rintro u v hu hv ⟨x, -, hxu⟩ ⟨y, -, hyv⟩
    by_contra hcon
    obtain ⟨g, hg1⟩ : ∃ g : C(X, OMA.S_mo_278914.Fork), ∀ z, (g z).1 = (z ∈ u, z ∈ v) :=
      ⟨⟨fun z => ⟨(z ∈ u, z ∈ v), fun h => hcon ⟨z, Set.mem_univ z, h.1, h.2⟩⟩,
        ((isOpen_iff_continuous_mem.1 hu).prodMk
          (isOpen_iff_continuous_mem.1 hv)).subtype_mk _⟩,
        fun _ => rfl⟩
    rcases hg g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have h2 : False = (g y).1.2 :=
        congrArg (fun h : C(X, OMA.S_mo_278914.Fork) => (h y).1.2) hf
      rw [hg1 y] at h2
      exact h2.mpr hyv
    · have h2 : False = (g x).1.1 :=
        congrArg (fun h : C(X, OMA.S_mo_278914.Fork) => (h x).1.1) hf
      rw [hg1 x] at h2
      exact h2.mpr hxu
