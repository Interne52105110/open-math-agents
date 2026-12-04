import OMAStatements.S_mo_334453
import Mathlib

/-!
Suppose four distinct tiles `v 0, …, v 3` are pairwise related. Since `v` is injective, for each
`i` there is at most one `j` with `across (v i) = v j`; record its index as `o i` (any value if
there is none). Each of the six pairs `{i, j}` then needs `j = o i` or `i = o j`, but the four
values `o 0, …, o 3` can serve at most four pairs, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334453.main := by
  intro Tile across
  rintro ⟨v, hv, h⟩
  have hex : ∀ i : Fin 4, ∃ o : ℕ, ∀ j : Fin 4, across (v i) = v j → j.val = o := by
    intro i
    by_cases hi : ∃ j : Fin 4, across (v i) = v j
    · obtain ⟨j, hj⟩ := hi
      exact ⟨j.val, fun k hk => congrArg Fin.val (hv (hk.symm.trans hj))⟩
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hi⟩
  choose o ho using hex
  have h01 : 1 = o 0 ∨ 0 = o 1 := (h 0 1 (by decide)).imp (ho 0 1) (ho 1 0)
  have h02 : 2 = o 0 ∨ 0 = o 2 := (h 0 2 (by decide)).imp (ho 0 2) (ho 2 0)
  have h03 : 3 = o 0 ∨ 0 = o 3 := (h 0 3 (by decide)).imp (ho 0 3) (ho 3 0)
  have h12 : 2 = o 1 ∨ 1 = o 2 := (h 1 2 (by decide)).imp (ho 1 2) (ho 2 1)
  have h13 : 3 = o 1 ∨ 1 = o 3 := (h 1 3 (by decide)).imp (ho 1 3) (ho 3 1)
  have h23 : 3 = o 2 ∨ 2 = o 3 := (h 2 3 (by decide)).imp (ho 2 3) (ho 3 2)
  omega
