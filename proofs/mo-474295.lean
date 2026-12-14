import OMAStatements.S_mo_474295
import Mathlib

/-!
Each oracle can have its own hard-coded output on the empty program.
At the singleton oracle encoding the alleged overhead, choose an output
missing from the finite set of programs within that overhead.
-/

open OMA.S_mo_474295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474295.main) := by
  classical
  rintro ⟨⟨U, _, opt⟩, _⟩
  have avoid (A : Set ℕ) : ∃ x : List Bool, ∀ q : List Bool, q.length ≤ sInf A → x ∉ U A q := by
    let B := Σ i : Fin (sInf A + 1), Fin i.val → Bool
    let out (b : B) := if h : (U A (List.ofFn b.2)).Dom then
      (U A (List.ofFn b.2)).get h else []
    obtain ⟨x, hx⟩ := (Set.finite_range out).exists_notMem
    refine ⟨x, fun q hq h => hx ⟨⟨⟨q.length, Nat.lt_succ_of_le hq⟩, q.get⟩, ?_⟩⟩
    change (if hd : (U A (List.ofFn q.get)).Dom then
      (U A (List.ofFn q.get)).get hd else []) = x
    rw [List.ofFn_get, dif_pos h.fst]
    exact h.snd
  choose x hx using avoid
  let V (A : Set ℕ) (p : List Bool) : Part (List Bool) :=
    ↑(if p = [] then some (x A) else none : Option (List Bool))
  have hv : OraclePrefixMachine V := by
    intro A
    constructor
    · exact (Computable.ofOption (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
        (Primrec.const (some (x A))) (Primrec.const none)).to_comp).recursiveIn
    · intro p q hp hq _
      have onlyNil (r : List Bool) (hr : (V A r).Dom) : r = [] := by
        by_contra hn
        unfold V at hr
        rw [if_neg hn] at hr
        exact hr
      exact (onlyNil p hp).trans (onlyNil q hq).symm
  obtain ⟨c, hc⟩ := opt V hv
  obtain ⟨q, hq, hl⟩ := hc {c} [] (x {c}) (by exact Part.mem_some _)
  exact hx {c} q (by simpa using hl) hq
