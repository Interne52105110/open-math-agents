import OMAStatements.S_mo_107341
import Mathlib

/-!
The search list of `Solve` contains every finite family of bicliques (every finset is the
`toFinset` of a sublist of the sorted universe). So `argmin` over the covering families of that
list is `none` exactly when no family covers, and otherwise returns a covering family of minimal
weight.
-/

theorem OMA.solution : type_of% @OMA.S_mo_107341.main := by
  intro L R A _ _ _ _ _ _ adj _ cL cR
  have gen : ∀ fs : List (Finset (OMA.S_mo_107341.Biclique L R)), (∀ F, F ∈ fs) →
      (List.argmin (OMA.S_mo_107341.Weight cL cR)
          (fs.filter fun F => decide (OMA.S_mo_107341.Covers adj F)) = none ↔
        ¬ ∃ F, OMA.S_mo_107341.Covers adj F) ∧
      (∀ F, List.argmin (OMA.S_mo_107341.Weight cL cR)
          (fs.filter fun F => decide (OMA.S_mo_107341.Covers adj F)) = some F →
        OMA.S_mo_107341.Covers adj F ∧ ∀ G, OMA.S_mo_107341.Covers adj G →
          OMA.S_mo_107341.Weight cL cR F ≤ OMA.S_mo_107341.Weight cL cR G) := by
    intro fs hall
    constructor
    · constructor
      · rintro h ⟨F, hF⟩
        have hm : F ∈ fs.filter fun F => decide (OMA.S_mo_107341.Covers adj F) :=
          List.mem_filter.mpr ⟨hall F, decide_eq_true hF⟩
        rw [List.argmin_eq_none.mp h] at hm
        cases hm
      · intro h
        exact List.argmin_eq_none.mpr
          (List.filter_eq_nil_iff.mpr fun F _ hF => h ⟨F, of_decide_eq_true hF⟩)
    · intro F hF
      have hmem : F ∈ List.argmin (OMA.S_mo_107341.Weight cL cR)
          (fs.filter fun F => decide (OMA.S_mo_107341.Covers adj F)) := hF
      obtain ⟨_, hc⟩ := List.mem_filter.mp (List.argmin_mem hmem)
      refine ⟨of_decide_eq_true hc, fun G hG => ?_⟩
      exact List.le_of_mem_argmin (List.mem_filter.mpr ⟨hall G, decide_eq_true hG⟩) hmem
  have subL : ∀ S : Finset L,
      S ∈ ((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset := by
    intro S
    refine List.mem_map.mpr ⟨((Finset.univ : Finset L).sort (· ≤ ·)).filter
      (fun x => decide (x ∈ S)), List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext x
    simp
  have subR : ∀ S : Finset R,
      S ∈ ((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset := by
    intro S
    refine List.mem_map.mpr ⟨((Finset.univ : Finset R).sort (· ≤ ·)).filter
      (fun x => decide (x ∈ S)), List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext x
    simp
  have allK : ∀ K : OMA.S_mo_107341.Biclique L R,
      K ∈ (((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset).flatMap
        fun l => (((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset).map
          fun r => (l, r) :=
    fun K => List.mem_flatMap.mpr ⟨K.1, subL K.1, List.mem_map.mpr ⟨K.2, subR K.2, rfl⟩⟩
  have allF : ∀ ks : List (OMA.S_mo_107341.Biclique L R), (∀ K, K ∈ ks) →
      ∀ F : Finset (OMA.S_mo_107341.Biclique L R), F ∈ ks.sublists.map List.toFinset := by
    intro ks hks F
    refine List.mem_map.mpr ⟨ks.filter (fun K => decide (K ∈ F)),
      List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext K
    simp [hks]
  exact gen _ (allF _ allK)
