import OMAStatements.S_mo_416850
import Mathlib

/-!
The space may be chosen after a case split on the continuum hypothesis.
If CH holds we take the one-point space, which is countably tight.
If CH fails we take `Option ℝ` where a set is open iff it misses `none` or is
co-countable: it is Hausdorff, `none` is in the closure of the (uncountable)
set of the other points, but in the closure of no countable subset of it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  by_cases hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · refine ⟨Unit, inferInstance, inferInstance, fun _ => ?_, fun h => absurd hCH h⟩
    intro A x hx
    exact ⟨A, subset_rfl, Set.to_countable A, hx⟩
  · obtain ⟨τ, hτ⟩ : ∃ τ : TopologicalSpace (Option ℝ),
        ∀ U : Set (Option ℝ), @IsOpen _ τ U ↔ (none ∈ U → Uᶜ.Countable) := by
      refine ⟨{ IsOpen := fun U => none ∈ U → Uᶜ.Countable
                isOpen_univ := ?_
                isOpen_inter := ?_
                isOpen_sUnion := ?_ }, fun U => Iff.rfl⟩
      · intro _
        rw [Set.compl_univ]
        exact Set.countable_empty
      · intro U V hU hV h
        rw [Set.compl_inter]
        exact (hU h.1).union (hV h.2)
      · intro S hS h
        obtain ⟨U, hUS, hU⟩ := h
        exact (hS U hUS hU).mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))
    refine ⟨Option ℝ, τ, ?_, fun h => absurd h hCH, fun _ => ?_⟩
    · refine @T2Space.mk _ τ ?_
      intro x y hxy
      by_cases hy : y = none
      · subst hy
        refine ⟨{x}, {x}ᶜ, (hτ _).2 ?_, (hτ _).2 ?_, Set.mem_singleton x, ?_, disjoint_compl_right⟩
        · intro h
          exact absurd (Set.mem_singleton_iff.1 h).symm hxy
        · intro _
          rw [compl_compl]
          exact Set.countable_singleton x
        · intro h
          exact hxy (Set.mem_singleton_iff.1 h).symm
      · refine ⟨{y}ᶜ, {y}, (hτ _).2 ?_, (hτ _).2 ?_, hxy, Set.mem_singleton y, disjoint_compl_left⟩
        · intro _
          rw [compl_compl]
          exact Set.countable_singleton y
        · intro h
          exact absurd (Set.mem_singleton_iff.1 h).symm hy
    · intro hT
      have hcl : (none : Option ℝ) ∈ @closure _ τ ({none}ᶜ : Set (Option ℝ)) := by
        rw [@mem_closure_iff _ τ]
        intro o ho hno
        by_contra hne
        have hsub : ({none}ᶜ : Set (Option ℝ)) ⊆ oᶜ := by
          intro z hz hzo
          exact hne ⟨z, hzo, hz⟩
        have hc : ({none}ᶜ : Set (Option ℝ)).Countable := ((hτ o).1 ho hno).mono hsub
        have hR : ((some : ℝ → Option ℝ) ⁻¹' ({none}ᶜ : Set (Option ℝ))).Countable :=
          hc.preimage (Option.some_injective ℝ)
        refine Cardinal.not_countable_real (hR.mono ?_)
        intro r _
        exact Option.some_ne_none r
      obtain ⟨B, hBA, hBc, hB⟩ := hT {none}ᶜ none hcl
      have hopen : @IsOpen _ τ Bᶜ := (hτ _).2 (fun _ => by rw [compl_compl]; exact hBc)
      have hn : (none : Option ℝ) ∈ Bᶜ := fun h => hBA h rfl
      obtain ⟨z, hz1, hz2⟩ := (@mem_closure_iff _ τ _ _).1 hB Bᶜ hopen hn
      exact hz1 hz2
