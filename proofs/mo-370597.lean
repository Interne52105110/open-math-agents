import OMAStatements.S_mo_370597
import Mathlib

/-!
Matrix powers record the iterated transition. Before a first visit to
the cemetery no state can repeat, so any such visit occurs by the
cardinality bound. Apply this to both the ordinary and stopped walks.
-/

open OMA.S_mo_370597 in
theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  classical
  intro a b n full k
  let S := Config a b n
  let N := Fintype.card S
  have pow (f : Option S → Option S) (m : ℕ) (x y : Option S) :
      (transfer f ^ m) x y = if f^[m] x = y then 1 else 0 := by
    induction m generalizing x with
    | zero =>
              by_cases h : x = y
              · simp [h]
              · rw [pow_zero, Matrix.one_apply, if_neg h, Function.iterate_zero_apply, if_neg h]
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply]
      rw [Finset.sum_eq_single (f x)]
      · rw [ih]
        simp [transfer]
      · intro j _ hj
        simp [transfer, Ne.symm hj]
      · simp
  have live (f : Option S → Option S) (hf : f none = none) (s : S)
      (hs : f^[N] (some s) ≠ none) : ∀ m : ℕ, f^[m] (some s) ≠ none := by
    by_contra! h
    let m := Nat.find h
    have hm : f^[m] (some s) = none := Nat.find_spec h
    have prior (j : ℕ) (hj : j < m) : f^[j] (some s) ≠ none := Nat.find_min h hj
    have big : N < m := by
      by_contra! le
      apply hs
      rw [← Nat.sub_add_cancel le, Function.iterate_add_apply, hm, Function.iterate_fixed hf]
    let g : Fin m → S := fun i => (f^[i.val] (some s)).get
      (Option.isSome_iff_ne_none.mpr (prior i i.isLt))
    have eg (i : Fin m) : some (g i) = f^[i.val] (some s) := Option.some_get _
    have sep (i j : Fin m) (lt : i.val < j.val) (e : g i = g j) : False := by
      have eq := (eg i).symm.trans ((congrArg some e).trans (eg j))
      apply prior (m - j.val + i.val) (by omega)
      rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel j.isLt.le, hm]
    have inj : Function.Injective g := by
      intro i j e
      rcases lt_trichotomy i.val j.val with l | l | l
      · exact (sep i j l e).elim
      · exact Fin.ext l
      · exact (sep j i l e.symm).elim
    have le := Fintype.card_le_of_injective g inj
    rw [Fintype.card_fin] at le
    exact big.not_ge le
  let ret (s : S) (r : ℕ) := ∃ t, step^[r] (some s) = some t ∧ returned full s t = true
  have walk (s : S) (m : ℕ) :
      (stop full s)^[m] (some s) =
        if ∃ r, 0 < r ∧ r ≤ m ∧ ret s r then none else step^[m] (some s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have split : (∃ r, 0 < r ∧ r ≤ m + 1 ∧ ret s r) ↔
          (∃ r, 0 < r ∧ r ≤ m ∧ ret s r) ∨ ret s (m+1) := by
        constructor
        · rintro ⟨r, hr, le, e⟩
          rcases le.eq_or_lt with rfl | l
          · exact Or.inr e
          · exact Or.inl ⟨r, hr, by omega, e⟩
        · rintro (⟨r, hr, le, e⟩ | e)
          · exact ⟨r, hr, by omega, e⟩
          · exact ⟨_, by omega, le_rfl, e⟩
      rw [Function.iterate_succ_apply', ih, split]
      by_cases h : ∃ r, 0 < r ∧ r ≤ m ∧ ret s r
      · rw [if_pos h, if_pos (Or.inl h)]
        rfl
      rw [if_neg h, or_iff_right h]
      unfold stop ret
      rw [Function.iterate_succ_apply']
      cases step (step^[m] (some s)) with
      | none => simp
      | some t => cases e : returned full s t <;> simp [e]
  unfold maximum
  dsimp only
  rw [Finset.sup_le_iff]
  constructor
  · intro h s hs
    let m := min k N
    have e := Finset.sup_le_iff.mp (h s (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [pow, if_neg (hs N)]⟩)) m
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right k N)))
    by_cases hr : ∃ r, 0 < r ∧ r ≤ m ∧ ret s r
    · obtain ⟨r, pos, le, t, ht⟩ := hr
      exact ⟨r, pos, le.trans (min_le_left _ _), t, ht⟩
    rw [pow, walk, if_neg hr, if_neg (hs m), if_pos rfl] at e
    exact (Nat.not_succ_le_self m e).elim
  · intro h s hs
    have he := (Finset.mem_filter.mp hs).2
    rw [pow] at he
    have alive := live step rfl s (by intro eq; rw [if_pos eq] at he; contradiction)
    obtain ⟨r, pos, le, hr⟩ := h s alive
    apply Finset.sup_le_iff.mpr
    intro m hm
    split_ifs with e
    · rw [pow] at e
      have safe : (stop full s)^[m] (some s) ≠ none := by
        intro eq
        rw [if_pos eq] at e
        contradiction
      have dead : (stop full s)^[r] (some s) = none := by
        rw [walk, if_pos (show ∃ j, 0 < j ∧ j ≤ r ∧ ret s j from ⟨r,pos,le_rfl,hr⟩)]
      apply le_min
      · by_contra! l
        apply safe
        rw [walk, if_pos (show ∃ j, 0 < j ∧ j ≤ m ∧ ret s j from ⟨r,pos,by omega,hr⟩)]
      · have ml : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        change m + 1 ≤ N
        by_contra! l
        have eq : m = N := by omega
        rw [eq] at safe
        exact live (stop full s) rfl s safe r dead
    · exact Nat.zero_le _
