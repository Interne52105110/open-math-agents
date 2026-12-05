import OMAStatements.S_mo_461162
import Mathlib

/-!
Part 1: cover `U` by the singleton opens of its points. Two distinct singletons meet in `⊥`, and the
sections of a sheaf over `⊥` form a subsingleton (unique gluing of the empty family), so every family
of point sections is compatible; unique gluing then gives bijectivity of the restriction map.
Part 2: on the empty space, the constant `PUnit` presheaf is a sheaf, its sections over `⊥` are
inhabited while the sigma type over the points of `⊥` is empty.
-/

open CategoryTheory Opposite TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  refine ⟨fun X _ F hF U => ?_, fun h => ?_⟩
  · have key : ∀ (P : X → Prop) (V : {x // P x} → Opens X) (W : Opens X) (iUV : ∀ i, V i ⟶ W),
        W = iSup V → ∀ sf : ∀ i, F.obj (op (V i)), TopCat.Presheaf.IsCompatible F V sf →
          ∃! s : F.obj (op W), ∀ i, F.map (iUV i).op s = sf i := by
      intro P V W iUV hW sf hsf
      subst hW
      have e : iUV = fun i => Opens.leSupr V i := funext fun i => Subsingleton.elim _ _
      subst e
      exact hF.isSheafUniqueGluing_types sf hsf
    have sub : ∀ W : Opens X, W = ⊥ → ∀ a b : F.obj (op W), a = b := by
      intro W hW a b
      obtain ⟨s, -, hs⟩ := key (fun _ => False) (fun i => False.elim i.2) W
        (fun i => False.elim i.2) (hW.trans (iSup_of_empty _).symm) (fun i => False.elim i.2)
        (fun i => False.elim i.2)
      exact (hs a (fun i => False.elim i.2)).trans (hs b (fun i => False.elim i.2)).symm
    let V : U → Opens X := fun x => OMA.S_mo_461162.pointOpen (x : X)
    have hU : U = iSup V := by
      apply le_antisymm
      · intro x hx
        exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, Set.mem_singleton x⟩
      · exact iSup_le fun i => Set.singleton_subset_iff.mpr i.2
    let iUV : ∀ x : U, V x ⟶ U := fun x =>
      homOfLE (show OMA.S_mo_461162.pointOpen (x : X) ≤ U from Set.singleton_subset_iff.mpr x.2)
    have hc : ∀ sf : ∀ x : U, F.obj (op (V x)), TopCat.Presheaf.IsCompatible F V sf := by
      intro sf i j
      by_cases hij : i = j
      · subst hij
        rfl
      · apply sub
        apply eq_bot_iff.2
        intro x hx
        rw [Opens.mem_inf] at hx
        exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 hx.1).symm.trans
          (Set.mem_singleton_iff.1 hx.2))) hij
    have hcov := fun sf => key (· ∈ U) V U iUV hU sf (hc sf)
    constructor
    · intro s t hst
      obtain ⟨g, -, hg⟩ := hcov (OMA.S_mo_461162.pointRestrictions F U s)
      exact (hg s fun x => rfl).trans (hg t fun x => (congrFun hst x).symm).symm
    · intro f
      obtain ⟨s, hs, -⟩ := hcov f
      exact ⟨s, funext hs⟩
  · refine (h (TopCat.of PEmpty) ((Functor.const _).obj PUnit) ?_ ⊥).elim
      fun e => PEmpty.elim (e PUnit.unit).1.1
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
    intro ι U sf _
    exact ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
