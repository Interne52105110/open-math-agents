import OMAStatements.S_mo_46083
import Mathlib

/-!
Part 1: given an object `c0`, let `D` be `Option C` with the category induced from `C × ULift Bool`
by `some c ↦ (c, true)` and `none ↦ (c0, false)`. The inclusion `i c = some c` is fully faithful,
the first projection `r` is left adjoint to it, and `none` has no map into it from the image of `i`,
so it is not isomorphic to any `i c`. The converse direction uses `r.obj p`.
Part 2: in a finite chain, a reflector exists iff `⊤ ∈ s` (take the least element of `s` above `a`),
and such sets correspond to arbitrary subsets of the elements other than `⊤`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_46083.main := by
  classical
  refine ⟨fun C _ => ⟨fun ⟨c0⟩ => ?_, fun ⟨_, _, _, r, p, _⟩ => ⟨r.obj p⟩⟩, fun α _ _ _ => ?_⟩
  · let F : Option C → C × Set (c0 ⟶ c0) :=
      fun o => o.elim (c0, ∅) (fun c => (c, Set.univ))
    let i : C ⥤ InducedCategory (C × Set (c0 ⟶ c0)) F :=
      { obj := fun c => some c
        map := fun {c c'} f =>
          InducedCategory.homMk
            ((f, 𝟙 (Set.univ : Set (c0 ⟶ c0))) : ((c, Set.univ) : C × Set (c0 ⟶ c0)) ⟶
              (c', Set.univ))
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let r : InducedCategory (C × Set (c0 ⟶ c0)) F ⥤ C :=
      inducedFunctor F ⋙ CategoryTheory.Prod.fst C (Set (c0 ⟶ c0))
    refine ⟨InducedCategory (C × Set (c0 ⟶ c0)) F, inferInstance, i, r, none, ?_, ?_, ?_, ?_⟩
    · exact ⟨{ preimage := fun g => g.hom.1
               map_preimage := fun _ => rfl
               preimage_map := fun _ => rfl }⟩
    · refine ⟨Adjunction.mkOfHomEquiv
        { homEquiv := fun y x =>
            { toFun := fun f => InducedCategory.homMk
                ((f, homOfLE (show (F y).2 ≤ Set.univ from Set.subset_univ _)) :
                  F y ⟶ (x, Set.univ))
              invFun := fun g => g.hom.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          homEquiv_naturality_left_symm := fun _ _ => rfl
          homEquiv_naturality_right := fun _ _ => rfl }⟩
    · intro x
      refine ⟨fun e => ?_⟩
      have h : (Set.univ : Set (c0 ⟶ c0)) ⊆ ∅ := leOfHom e.hom.hom.2
      exact Set.notMem_empty _ (h (Set.mem_univ (𝟙 c0)))
    · intro y hy
      cases y with
      | none => exact (hy.false (Iso.refl _)).elim
      | some c => exact ⟨c, rfl⟩
  · have hR : ∀ s : Set α, OMA.S_mo_46083.Reflective s ↔ ⊤ ∈ s := by
      intro s
      constructor
      · rintro ⟨r, gc⟩
        have h1 : ⊤ ≤ (r ⊤).val := (gc ⊤ (r ⊤)).1 le_rfl
        have h2 : (r ⊤).val = ⊤ := top_le_iff.1 h1
        exact h2 ▸ (r ⊤).2
      · intro h
        have hne : ∀ a : α, (Finset.univ.filter (fun b => b ∈ s ∧ a ≤ b)).Nonempty :=
          fun a => ⟨⊤, by simp [h]⟩
        have hmem : ∀ a : α, (Finset.univ.filter (fun b => b ∈ s ∧ a ≤ b)).min' (hne a) ∈ s ∧
            a ≤ (Finset.univ.filter (fun b => b ∈ s ∧ a ≤ b)).min' (hne a) := by
          intro a
          have := Finset.min'_mem _ (hne a)
          simpa using this
        refine ⟨fun a => ⟨_, (hmem a).1⟩, fun a b => ?_⟩
        constructor
        · intro hab
          exact le_trans (hmem a).2 hab
        · intro hab
          exact Finset.min'_le _ b.val (by simp [b.2, hab])
    refine ⟨hR, ⟨⟨⟨fun s => {x | x.val ∈ s.val},
      fun t => ⟨{a | a = ⊤ ∨ ∃ h : a ≠ ⊤, (⟨a, h⟩ : {x : α // x ≠ ⊤}) ∈ t},
        (hR _).2 (Or.inl rfl)⟩, ?_, ?_⟩, ?_⟩⟩⟩
    · intro s
      have hs : ⊤ ∈ s.val := (hR _).1 s.2
      apply Subtype.ext
      ext a
      by_cases ha : a = ⊤
      · subst ha
        simp [hs]
      · simp [ha]
    · intro t
      ext x
      simp [x.2]
    · intro s s'
      have hs' : ⊤ ∈ s'.val := (hR _).1 s'.2
      constructor
      · intro h a ha
        by_cases hat : a = ⊤
        · subst hat
          exact hs'
        · exact h (a := ⟨a, hat⟩) ha
      · intro h x hx
        exact h hx
