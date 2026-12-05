import OMAStatements.S_mo_165691
import Mathlib

/-!
The differential is extended additively from words via `Finsupp.liftAddHom`. Prepending a letter is a
contracting homotopy for the action (one-line check on single words), which with the commutation of
the actions gives `D ∘ D = 0` by induction on the word length. With the zero bracket every Loday face
is a single word, so the Loday boundary with processed prefix `p` is the differential followed by
prepending `p`.
-/

open OMA.S_mo_165691 in
theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm act
  have hp : ∀ (i : ι) w (x : M), prepend i (Finsupp.single w x) = Finsupp.single (i :: w) x :=
    fun i w x => Finsupp.embDomain_single _ _ _
  have hadd : ∀ w (m m' : M), differential act w (m + m') =
      differential act w m + differential act w m' := by
    intro w
    induction w with
    | nil =>
      intro m m'
      show (0 : List ι →₀ M) = 0 + 0
      exact (add_zero 0).symm
    | cons i w ih =>
      intro m m'
      simp only [differential, map_add, Finsupp.single_add, ih]
      abel
  obtain ⟨D, hD⟩ : ∃ D : (List ι →₀ M) →+ (List ι →₀ M),
      ∀ w m, D (Finsupp.single w m) = differential act w m :=
    ⟨Finsupp.liftAddHom (fun w => AddMonoidHom.mk' (differential act w) (hadd w)), fun w m => by
      simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]⟩
  have hRs : ∀ i (w : List ι) (x : M), Finsupp.mapRange.addMonoidHom (act i) (Finsupp.single w x) =
      Finsupp.single w (act i x) := fun i _ _ => Finsupp.mapRange_single (hf := (act i).map_zero)
  have h4 : ∀ i z, D (prepend i z) + prepend i (D z) = Finsupp.mapRange (act i) (map_zero _) z := by
    intro i z
    have key : D.comp (prepend i) + (prepend i).comp D = Finsupp.mapRange.addMonoidHom (act i) := by
      refine Finsupp.addHom_ext fun w m => ?_
      rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hp, hD, hD, hRs]
      show Finsupp.single w (act i m) - prepend i (differential act w m) +
        prepend i (differential act w m) = _
      exact sub_add_cancel _ _
    exact DFunLike.congr_fun key z
  have hpr : ∀ i (j : ι) (z : List ι →₀ M), Finsupp.mapRange.addMonoidHom (act i) (prepend j z) =
      prepend j (Finsupp.mapRange.addMonoidHom (act i) z) := by
    intro i j z
    have key : (Finsupp.mapRange.addMonoidHom (act i)).comp (prepend j) =
        (prepend j).comp (Finsupp.mapRange.addMonoidHom (act i)) := by
      refine Finsupp.addHom_ext fun w m => ?_
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hp, hRs, hRs, hp]
    exact DFunLike.congr_fun key z
  have hcomm : ∀ i w (m : M), differential act w (act i m) =
      Finsupp.mapRange.addMonoidHom (act i) (differential act w m) := by
    intro i w
    induction w with
    | nil =>
      intro m
      show (0 : List ι →₀ M) = Finsupp.mapRange.addMonoidHom (act i) 0
      exact (map_zero _).symm
    | cons j w ih =>
      intro m
      show Finsupp.single w (act j (act i m)) - prepend j (differential act w (act i m)) =
        Finsupp.mapRange.addMonoidHom (act i)
          (Finsupp.single w (act j m) - prepend j (differential act w m))
      have hc : act j (act i m) = act i (act j m) := comm j i m
      rw [map_sub, hRs, hpr, ih, hc]
  have hDD : ∀ w (m : M), D (differential act w m) = 0 := by
    intro w
    induction w with
    | nil =>
      intro m
      exact map_zero D
    | cons i w ih =>
      intro m
      show D (Finsupp.single w (act i m) - prepend i (differential act w m)) = 0
      have h := h4 i (differential act w m)
      rw [ih, map_zero, add_zero] at h
      rw [map_sub, hD, h, hcomm]
      exact sub_self _
  have h3 : ∀ z, D (D z) = 0 := by
    have key : D.comp D = 0 := Finsupp.addHom_ext fun w m => by
      rw [AddMonoidHom.comp_apply, hD, hDD, AddMonoidHom.zero_apply]
    exact fun z => DFunLike.congr_fun key z
  have hface : ∀ j s p (m : M), lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m =
      Finsupp.single (p ++ s) (act j m) := by
    intro j s p
    induction p with
    | nil =>
      intro m
      rfl
    | cons a p ih =>
      intro m
      simp only [lodayFace, ih, hp, Finsupp.sum_zero_index, add_zero, List.cons_append]
  have hPs : ∀ (p w : List ι) (x : M),
      Finsupp.mapDomain.addMonoidHom (fun w : List ι => p ++ w) (Finsupp.single w x) =
        Finsupp.single (p ++ w) x := fun _ _ _ => Finsupp.mapDomain_single
  have hPp : ∀ (p : List ι) (j : ι) (z : List ι →₀ M),
      Finsupp.mapDomain.addMonoidHom (fun w : List ι => (p ++ [j]) ++ w) z =
        Finsupp.mapDomain.addMonoidHom (fun w : List ι => p ++ w) (prepend j z) := by
    intro p j z
    have key : (Finsupp.mapDomain.addMonoidHom (M := M) (fun w : List ι => (p ++ [j]) ++ w)) =
        (Finsupp.mapDomain.addMonoidHom (fun w : List ι => p ++ w)).comp (prepend j) := by
      refine Finsupp.addHom_ext fun w m => ?_
      rw [AddMonoidHom.comp_apply, hp, hPs, hPs, List.append_assoc, List.singleton_append]
    exact DFunLike.congr_fun key z
  have hL : ∀ w p (m : M), lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m =
      Finsupp.mapDomain.addMonoidHom (fun w : List ι => p ++ w) (differential act w m) := by
    intro w
    induction w with
    | nil =>
      intro p m
      rw [lodayBoundary]
      exact (map_zero _).symm
    | cons j s ih =>
      intro p m
      rw [lodayBoundary, hface, ih, hPp]
      show _ = Finsupp.mapDomain.addMonoidHom (fun w : List ι => p ++ w)
        (Finsupp.single s (act j m) - prepend j (differential act s m))
      rw [map_sub, hPs]
  have hid : (fun w : List ι => [] ++ w) = id := funext List.nil_append
  refine ⟨D, hD, fun w m => ?_, h3, h4⟩
  rw [hD, hL]
  show _ = Finsupp.mapDomain (fun w : List ι => [] ++ w) _
  rw [hid, Finsupp.mapDomain_id]
