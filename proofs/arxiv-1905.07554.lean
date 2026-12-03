import OMAStatements.S_arxiv_1905_07554
import Mathlib

/-!
Induction on n, peeling the last element of the list (the one applied first by foldr).
For n = 0 the list is a singleton and the bracket of two degree-zero elements vanishes.
For n + 1, bracketing y of degree n + 1 with a degree-zero element gives degree n,
and the induction hypothesis applies to the remaining list.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ h1 h0 n
  induction n with
  | zero =>
    intro xs hlen hxs y hy
    match xs, hlen with
    | [x], _ => simpa using h0 x (hxs x (by simp)) y hy
  | succ n ih =>
    intro xs hlen hxs y hy
    rcases List.eq_nil_or_concat xs with rfl | ⟨init, last, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append, List.foldr_append]
      have hlast : last ∈ G 0 := hxs last (by simp)
      have hb : ⁅last, y⁆ ∈ G n := by
        simpa using h1 0 (n + 1) (Or.inr (Nat.succ_pos n)) last hlast y hy
      exact ih init (by simpa using hlen) (fun x hx => hxs x (by simp [hx])) _ hb
