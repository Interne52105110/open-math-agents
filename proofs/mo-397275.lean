import OMAStatements.S_mo_397275
import Mathlib

/-!
Induction on the number of steps `n`, for all `f` at once. Writing
`T^[n+1] f = T^[n] (T f)`, the induction hypothesis gives a sum over paths `s` of length `n`
of the weight of `s` times `(T f)` at the endpoint of `s`, and `(T f)` at that endpoint is
`exp(-V(endpoint))` times the average of `f` over the last step `e`. Paths of length `n + 1`
are pairs `(e, s)` via `Fin.snoc`, the first `n + 1` positions of `snoc s e` are those of `s`,
and its final position is the endpoint of `s` plus the step `e`.
-/

open OMA.S_mo_397275 in
theorem OMA.solution : type_of% @OMA.S_mo_397275.main := by
  intro d V f n
  induction n generalizing f with
  | zero =>
    intro x
    have h0 : ∀ s : Fin 0 → Dir d, pos x s 0 = x := by
      intro s
      simp [pos]
    simp [h0]
  | succ n ih =>
    intro x
    have hpos : ∀ (m : ℕ) (s : Fin m → Dir d) (k : ℕ), m ≤ k →
        pos x s k = x + ∑ j : Fin m, step (s j) := by
      intro m s k hk
      unfold pos
      congr 1
      exact Finset.sum_congr rfl fun j _ => if_pos (lt_of_lt_of_le j.isLt hk)
    have hA : ∀ (e : Dir d) (s : Fin n → Dir d) (k : ℕ), k ≤ n →
        pos x (Fin.snoc (α := fun _ => Dir d) s e) k = pos x s k := by
      intro e s k hk
      simp [pos, Fin.sum_univ_castSucc, Nat.not_lt.mpr hk]
    have hB : ∀ (e : Dir d) (s : Fin n → Dir d),
        pos x (Fin.snoc (α := fun _ => Dir d) s e) (n + 1) = pos x s n + step e := by
      intro e s
      rw [hpos (n + 1) _ (n + 1) le_rfl, hpos n s n le_rfl, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_assoc]
    have hterm : ∀ (e : Dir d) (s : Fin n → Dir d),
        (∏ k : Fin (n + 1),
            Real.exp (-V (pos x (Fin.snocEquiv (fun _ => Dir d) (e, s)) k.val)))
          * f (pos x (Fin.snocEquiv (fun _ => Dir d) (e, s)) (n + 1))
        = (∏ k : Fin n, Real.exp (-V (pos x s k.val))) * Real.exp (-V (pos x s n))
          * f (pos x s n + step e) := by
      intro e s
      have hs : Fin.snocEquiv (fun _ => Dir d) (e, s) = Fin.snoc (α := fun _ => Dir d) s e := rfl
      rw [hs, Fin.prod_univ_castSucc, hB]
      congr 1
      congr 1
      · exact Finset.prod_congr rfl fun k _ =>
          congrArg (fun z => Real.exp (-V z)) (hA e s k.val k.isLt.le)
      · exact congrArg (fun z => Real.exp (-V z)) (hA e s n le_rfl)
    rw [Function.iterate_succ_apply, ih (T V f) x,
      ← Equiv.sum_comp (Fin.snocEquiv (fun _ => Dir d)), Fintype.sum_prod_type]
    simp only [hterm]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    simp only [T]
    generalize (2 * (d : ℝ)) = A
    ring
