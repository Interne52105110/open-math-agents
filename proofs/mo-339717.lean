import OMAStatements.S_mo_339717
import Mathlib

/-!
Closed images control the corners. A first strict deficit would persist
with strictly smaller slope until the common endpoint.
-/

open OMA.S_mo_339717 in
theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ f hf n D p q h
  obtain ⟨x, hp, hx⟩ := h
  obtain ⟨y, hy⟩ := (show (closure (stratum f n D q)).Nonempty from ⟨x,hx⟩).of_closure
  have hn := hp.1.trans hy.1.symm
  have step (a : ℕ → ℚ) (i : ℕ) : height a (i+1) = height a i + a i :=
    Finset.sum_range_succ _ _
  have bad (i : ℕ) (hi : i+1 ≤ n) (lt : height p (i+1) < height q (i+1)) :
      q i ≤ p i := by
    by_contra! h
    suffices aux : ∀ t j : ℕ, j+1+t = n → height p (j+1) < height q (j+1) →
        p j < q j → False from aux (n-(i+1)) i (by omega) lt h
    intro t
    induction t with
    | zero =>
      intro j hj l _
      have e : j+1 = n := by omega
      rw [e, hn] at l
      exact lt_irrefl _ l
    | succ t ih =>
      intro j hj l u
      have hj' : j+1 < n := by omega
      have v : q j ≤ q (j+1) := by
        by_contra! w
        apply l.not_ge
        apply hp.2.2.1 _ hj'.le
        apply closure_minimal _ (hf _ _).isClosed_range hx
        exact fun _ hz => hz.2.2.2 j hj' w
      have z := hp.2.1 j hj'
      apply ih (j+1) (by omega)
      · rw [step p (j+1), step q (j+1)]
        linarith
      · linarith
  refine ⟨hn, ?_⟩
  intro k hk
  suffices hh : height q k ≤ height p k from ⟨hh, by linarith⟩
  induction k with
  | zero => simp [height]
  | succ i ih =>
    by_contra! lt
    have := bad i hk lt
    rw [step, step] at lt
    linarith [ih (by omega)]
