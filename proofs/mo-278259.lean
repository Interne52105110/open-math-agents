import OMAStatements.S_mo_278259
import Mathlib

/-!
For each i choose a primitive recursive function agreeing with f on {0, ..., i}
(built by induction with if-then-else), and a code for it. For fixed n, the set of
good indices contains {i | n ≤ i}, whose complement is finite, hence it lies in U.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278259.main := by
  intro U hcof f
  have hp : ∀ i : ℕ, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n ≤ i, g n = f n := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun _ => f 0, Primrec.const (f 0), fun n hn => ?_⟩
      rw [Nat.le_zero.mp hn]
    | succ i ih =>
      obtain ⟨g, hg, hgf⟩ := ih
      refine ⟨fun n => if n = i + 1 then f (i + 1) else g n,
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (i + 1)))
          (Primrec.const (f (i + 1))) hg, fun n hn => ?_⟩
      by_cases h : n = i + 1
      · simp only [h, if_true]
      · simp only [h, if_false]
        exact hgf n (by omega)
  have hc : ∀ i, ∃ c : Nat.Partrec.Code, ∀ n ≤ i, c.eval n = Part.some (f n) := by
    intro i
    obtain ⟨g, hg, hgf⟩ := hp i
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Primrec.to_comp hg))
    refine ⟨c, fun n hn => ?_⟩
    rw [hc, ← hgf n hn]
    rfl
  choose e he using hc
  refine ⟨e, fun n => ?_⟩
  refine Filter.mem_of_superset (hcof {i | n ≤ i} ?_) (fun i hi => he i n hi)
  exact (Set.finite_Iio n).subset fun i (hi : ¬ n ≤ i) => (lt_of_not_ge hi : i < n)
