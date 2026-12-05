import OMAStatements.S_mo_56683
import Mathlib

/-!
Part 1: for `[[0], [1, 1]]` the mean of the means is `1/2` while the mean of the flattening is `2/3`.
Part 2: the weighted average of a single point is that point.
Part 3: by induction, the total weight and the weighted sum of the averages of the blocks equal the
total weight and the weighted sum of the flattened list, since `s w * (S / s w) = S` when `s w ≠ 0`.
-/

open OMA.S_mo_56683 in
theorem OMA.solution : type_of% @OMA.S_mo_56683.main := by
  refine ⟨⟨[[0], [1, 1]], by simp, by simp, ?_⟩, ?_⟩
  · norm_num [mean]
  intro A _ s
  refine ⟨?_, ?_⟩
  · intro p hp
    show (([p].map Prod.fst).sum, ([p].map (fun q => s q.1 * q.2)).sum / s ([p].map Prod.fst).sum) = p
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Prod.ext rfl (mul_div_cancel_left₀ _ hp)
  · intro xss hx
    have ha : ∀ yss : List (List (A × ℝ)),
        ((yss.map (avg s)).map Prod.fst).sum = (yss.flatten.map Prod.fst).sum := by
      intro yss
      induction yss with
      | nil => rfl
      | cons xs t ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append,
          List.sum_append]
        rfl
    have hb : ∀ yss : List (List (A × ℝ)), (∀ xs ∈ yss, s (xs.map Prod.fst).sum ≠ 0) →
        ((yss.map (avg s)).map (fun p => s p.1 * p.2)).sum
          = (yss.flatten.map (fun p => s p.1 * p.2)).sum := by
      intro yss
      induction yss with
      | nil => intro _; rfl
      | cons xs t ih =>
        intro h
        rw [List.map_cons, List.map_cons, List.sum_cons,
          ih (fun ys hy => h ys (List.mem_cons_of_mem _ hy)), List.flatten_cons, List.map_append,
          List.sum_append]
        congr 1
        have h0 : s (xs.map Prod.fst).sum ≠ 0 := h xs (by simp)
        show s (xs.map Prod.fst).sum * ((xs.map (fun p => s p.1 * p.2)).sum / s (xs.map Prod.fst).sum)
          = _
        exact mul_div_cancel₀ _ h0
    show (((xss.map (avg s)).map Prod.fst).sum,
        ((xss.map (avg s)).map (fun p => s p.1 * p.2)).sum / s ((xss.map (avg s)).map Prod.fst).sum)
      = ((xss.flatten.map Prod.fst).sum,
        (xss.flatten.map (fun p => s p.1 * p.2)).sum / s (xss.flatten.map Prod.fst).sum)
    rw [ha, hb xss hx]
