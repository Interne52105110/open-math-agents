import OMAStatements.S_mo_479388
import Mathlib

/-!
Split the product difference before passing to the limit. Summable successive distances imply the Cauchy criterion.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  constructor
  · intro o a b O A B da db _ hb ha' hb'
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ((ha'.const_mul c).add hb').congr (fun n => ?_)
      ring
    · refine ((hb'.const_mul A).add (ha'.mul hb)).congr (fun n => ?_)
      ring
    · intro c
      simp
  · intro f h
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    simpa only [Real.dist_eq] using h
