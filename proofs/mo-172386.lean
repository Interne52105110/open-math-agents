import OMAStatements.S_mo_172386
import Mathlib

/-!
Project a cone over the product square onto the two factors. Both maps
have the same composite with f, so they lift uniquely to the pullback.
-/

open OMA.S_mo_172386 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  have fac : relDiag f ≫ pbToProd f = absDiag X := by
    unfold relDiag pbToProd absDiag
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, pullback.lift_fst, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, pullback.lift_snd, prod.lift_snd]
  have sq : IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) := by
    have w : pbToProd f ≫ prod.map f f = (pullback.fst f f ≫ f) ≫ absDiag Y := by
      unfold pbToProd absDiag
      rw [prod.lift_map, pullback.condition]
      simp only [prod.comp_lift, Category.comp_id]
    have left (s : PullbackCone (prod.map f f) (absDiag Y)) :
        (s.fst ≫ prod.fst) ≫ f = s.snd := by
      have h := congrArg (fun u => u ≫ prod.fst) s.condition
      simpa only [absDiag, Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id] using h
    have right (s : PullbackCone (prod.map f f) (absDiag Y)) :
        (s.fst ≫ prod.snd) ≫ f = s.snd := by
      have h := congrArg (fun u => u ≫ prod.snd) s.condition
      simpa only [absDiag, Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id] using h
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
      (fun s => pullback.lift _ _ ((left s).trans (right s).symm)) ?_ ?_ ?_)
    · intro s
      unfold pbToProd
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, prod.lift_snd, pullback.lift_snd]
    · intro s
      rw [← Category.assoc, pullback.lift_fst]
      exact left s
    · intro s m hm _
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        simpa only [pbToProd, Category.assoc, prod.lift_fst] using
          congrArg (fun u => u ≫ prod.fst) hm
      · rw [pullback.lift_snd]
        simpa only [pbToProd, Category.assoc, prod.lift_snd] using
          congrArg (fun u => u ≫ prod.snd) hm
  refine ⟨fac, sq, ?_⟩
  intro P hc hp hy hf
  rw [← fac]
  exact hc _ _ hf (hp sq hy)
