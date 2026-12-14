import OMAStatements.S_mo_95911
import Mathlib

/-!
Directedness identifies every weight with the one at a fixed stage.
The compatible ratios then give elements of the limit group. On the open
set of positive weights their continuity can be checked coordinatewise.
-/

open OMA.S_mo_95911 in
theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ hI H _ _ _ _ directed b _ _
  let a := Classical.choice hI
  have hext {G : Type} [Group G] (x y : MilnorBG G)
      (hw : x.weight = y.weight) (hr : x.ratio = y.ratio) : x = y := by
    cases x
    cases y
    congr
  have hw (x : SpaceLimit b) (i : I) : (x.val a).weight = (x.val i).weight := by
    obtain ⟨k, ha, hi⟩ := directed a i
    exact (congrArg MilnorBG.weight (x.property a k ha)).symm.trans
      (congrArg MilnorBG.weight (x.property i k hi))
  let F : MilnorBG (groupLimit b) → SpaceLimit b := fun x =>
    ⟨fun i => x.map (limitProj b i), by
      intro i j h
      refine hext _ _ ?_ ?_
      · rfl
      funext u v
      exact (x.ratio u v).property i j h⟩
  let R (x : SpaceLimit b) : MilnorBG (groupLimit b) :=
    { weight := (x.val a).weight
      nonneg := (x.val a).nonneg
      finite_support := (x.val a).finite_support
      total := (x.val a).total
      ratio := fun u v => ⟨fun i => (x.val i).ratio u v, by
        intro i j h
        exact congrArg (fun z => z.ratio u v) (x.property i j h)⟩
      inactive := by
        intro u v h
        apply Subtype.ext
        funext i
        rw [hw x i] at h
        exact (x.val i).inactive u v h
      cocycle := by
        intro u v w hu hv hw'
        apply Subtype.ext
        funext i
        rw [hw x i] at hu hv hw'
        exact (x.val i).cocycle u v w hu hv hw' }
  have wo {G : Type} [Group G] [TopologicalSpace G] (u : ℕ) (U : Set ℝ)
      (h : IsOpen U) : IsOpen (MilnorBG.weightSet (G := G) u U) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨u, U, h, rfl⟩)
  have ro {G : Type} [Group G] [TopologicalSpace G] (u v : ℕ) (U : Set G)
      (h : IsOpen U) : IsOpen (MilnorBG.ratioSet u v U) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨u, v, U, h, rfl⟩)
  have cp (i : I) : Continuous (fun x : SpaceLimit b => x.val i) :=
    (continuous_apply i).comp (continuous_subtype_val (X := ∀ j, MilnorBG (H j)))
  refine ⟨{ toFun := F, invFun := R, left_inv := fun x => hext _ _ rfl rfl,
            right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
          fun _ _ => rfl⟩
  · intro x
    apply Subtype.ext
    funext i
    exact hext _ _ (hw x i) rfl
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_generateFrom_iff.mpr
    rintro _ (⟨u, U, hU, rfl⟩ | ⟨u, v, U, hU, rfl⟩)
    · exact wo u U hU
    · have hp : Continuous (limitProj b i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact ro u v _ (hU.preimage hp)
  · apply continuous_generateFrom_iff.mpr
    rintro _ (⟨u, U, hU, rfl⟩ | ⟨u, v, U, hU, rfl⟩)
    · exact (wo u U hU).preimage (cp a)
    · let S : Set (SpaceLimit b) := {x | 0 < (x.val a).weight u ∧ 0 < (x.val a).weight v}
      have hs : IsOpen S :=
        ((wo u _ isOpen_Ioi).preimage (cp a)).inter ((wo v _ isOpen_Ioi).preimage (cp a))
      have hc : ContinuousOn (fun x => (R x).ratio u v) S := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        have hi : ContinuousOn (fun x : SpaceLimit b => (x.val i).ratio u v) S := by
          apply (continuousOn_open_iff hs).mpr
          intro V hV
          have eq : S = {x : SpaceLimit b | 0 < (x.val i).weight u ∧ 0 < (x.val i).weight v} := by
            ext x
            change (0 < (x.val a).weight u ∧ 0 < (x.val a).weight v) ↔ _
            rw [hw x i]
            rfl
          rw [eq]
          exact (ro u v V hV).preimage (cp i)
        exact continuousOn_iff_continuous_domRestrict.mp hi
      exact (continuousOn_open_iff hs).mp hc U hU
