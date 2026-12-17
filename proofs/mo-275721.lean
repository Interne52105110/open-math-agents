import OMAStatements.S_mo_275721
import Mathlib

/-!
Extend frame agreement by the spanning principle. Glue the evaluations and
check the laws after restriction. Local lifts of one give lifts by scaling.
-/

open OMA.S_mo_275721 in
theorem OMA.solution : type_of% @OMA.S_mo_275721.main := by
  intro D
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro test
    have agree (i j V) (hi : D.sub V (D.chart i)) (hj : D.sub V (D.chart j)) :
        ∀ x, D.eval i hi x = D.eval j hj x := by
      apply D.spans i V hi (fun x => D.eval i hi x = D.eval j hj x)
      · rw [D.evalZero,D.evalZero]
      · intro b
        have h := congrArg (D.res (D.both hi hj)) (test i j b)
        rw [D.natural,D.natural,D.pullComp] at h
        exact h
      · intro x y hx hy
        rw [D.evalAdd,D.evalAdd,hx,hy]
      · intro a x hx
        rw [D.evalSmul,D.evalSmul,hx]
    have gl (V) (x : D.E V) : ∃ a : D.R V, ∀ i, D.res (D.left V i) a =
        D.eval i (D.right V i) (D.pull (D.left V i) x) := by
      apply D.glue V (fun i => D.eval i (D.right V i) (D.pull (D.left V i) x))
      intro i j W hi hj
      rw [D.natural,D.natural,D.pullComp,D.pullComp]
      exact agree _ _ _ _ _ _
    choose f hf using gl
    have loc (i V) (h : D.sub V (D.chart i)) (x : D.E V) : f V x = D.eval i h x := by
      apply D.separated
      intro j
      rw [hf,D.natural]
      exact agree _ _ _ _ _ _
    have nat (W V) (h : D.sub W V) (x : D.E V) :
        D.res h (f V x) = f W (D.pull h x) := by
      apply D.separated
      intro i
      rw [hf,D.resComp,← D.resComp (D.both (D.trans (D.left W i) h) (D.right W i))
        (D.left V i),hf,D.natural,D.pullComp,D.pullComp]
    refine ⟨f,⟨loc,nat,?_,?_⟩,?_⟩
    · intro V x y
      apply D.separated
      intro i
      rw [hf,D.pullAdd,D.evalAdd,D.resPlus,hf,hf]
    · intro V a x
      apply D.separated
      intro i
      rw [hf,D.pullSmul,D.evalSmul,D.resMul,hf]
    · intro g hg
      funext V x
      apply D.separated
      intro i
      rw [hg.2.1,hg.1 i _ (D.right V i),hf]
  · rintro ⟨f,hf,_⟩ i j b
    exact (hf.1 i _ (D.left (D.chart i) j) _).symm.trans
      (hf.1 j _ (D.right (D.chart i) j) _)
  · intro h f hf V a i
    obtain ⟨x,hx⟩ := h i _ (D.right V i)
    exact ⟨D.smul (D.res (D.left V i) a) x, by
      rw [hf.1 i _ (D.right V i), D.evalSmul,hx,D.mulOne]⟩
