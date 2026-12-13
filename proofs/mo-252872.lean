import OMAStatements.S_mo_252872
import Mathlib

/-!
Expand one square per induction step. For expectations the mixed
terms integrate to zero, leaving only the sum of squared increments.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_252872.main := by
  constructor
  · intro R _ X n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ih
  · intro Ω _ μ X n hs hm hi ho
    induction n with
    | zero => simp
    | succ n ih =>
      have hsum : Integrable (fun ω => ∑ k ∈ Finset.range n,
          (X (k + 1) ω - X k ω) ^ 2) μ :=
        integrable_finsetSum (f := fun k ω => (X (k+1) ω - X k ω)^2) (Finset.range n) (fun k _ => hi k)
      simp only [Finset.sum_range_succ]
      rw [integral_add hsum (hi n), ih, integral_sub (hs n) (hs 0),
        integral_sub (hs (n+1)) (hs 0)]
      have he : (fun ω => (X (n+1) ω - X n ω)^2) =
          fun ω => ((X (n+1) ω)^2 - (X n ω)^2) -
            2 * (X n ω * (X (n+1) ω - X n ω)) := by
        funext ω
        ring
      have hd : Integrable (fun ω => (X (n+1) ω)^2 - (X n ω)^2) μ := (hs (n+1)).sub (hs n)
      rw [he, integral_sub hd ((hm n).const_mul 2),
        integral_sub (hs (n+1)) (hs n), integral_const_mul, ho]
      ring
