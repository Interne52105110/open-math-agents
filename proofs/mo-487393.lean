import OMAStatements.S_mo_487393
import Mathlib

/-!
A descending chain has strictly increasing lengths. Its entries stabilize
at every index and give an infinite branch. Conversely the finite prefixes
of a branch form a chain. Use ordinal rank for the second characterization.
-/

open OMA.S_mo_487393 in
theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T ht
  constructor
  · rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    · intro h
      constructor
      rintro ⟨a, ha⟩
      have len (n : ℕ) : n ≤ (a n).val.length := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          obtain ⟨p, ne⟩ := ha n
          obtain ⟨l, hl⟩ := p
          cases l with
          | nil => exact (ne (by simpa using hl)).elim
          | cons x l =>
            rw [← hl, List.length_append, List.length_cons]
            omega
      have pref (i j : ℕ) (hij : i ≤ j) : (a i).val <+: (a j).val := by
        induction j, hij using Nat.le_induction with
        | base => exact List.prefix_refl _
        | succ j _ ih => exact ih.trans (ha j).1
      let f (i : ℕ) := (a (i+1)).val[i]'(len (i+1))
      apply h
      refine ⟨f, fun n => ht _ (a n).val ?_ (a n).property⟩
      have he : (List.range n).map f = (a n).val.take n := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (len n)]
        intro i hi hj
        have hin : i < n := by simpa using hi
        rw [List.getElem_map, List.getElem_range, List.getElem_take]
        obtain ⟨l, hl⟩ := pref (i+1) n hin
        have eq : ∀ (b : List α) (hb : i < b.length), (a (i+1)).val ++ l = b →
            f i = b[i] := by
          rintro _ _ rfl
          exact (List.getElem_append_left (len (i+1))).symm
        exact eq _ _ hl
      rw [he]
      exact List.take_prefix _ _
    · rintro h ⟨f, hf⟩
      apply h.false
      refine ⟨fun n => ⟨_, hf n⟩, ?_⟩
      intro n
      change (List.range n).map f <+: (List.range (n+1)).map f ∧
        (List.range n).map f ≠ (List.range (n+1)).map f
      rw [List.range_succ, List.map_append]
      exact ⟨⟨_, rfl⟩, fun e => by simpa using congrArg List.length e⟩
  · constructor
    · intro h
      let _ : IsWellFounded T (StrictExt T) := ⟨h⟩
      exact ⟨IsWellFounded.rank (StrictExt T), fun _ _ e => IsWellFounded.rank_lt_of_rel e⟩
    · rintro ⟨r, hr⟩
      exact Subrelation.wf (fun {_ _} h => hr _ _ h) (InvImage.wf r wellFounded_lt)
