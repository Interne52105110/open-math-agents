import OMAStatements.S_mo_413523
import Mathlib

/-!
A subset `I` in `P n i j` is determined by which of the `j - i - 1` elements
`i + 1 + t` strictly between `i` and `j` it contains.  We send `I` to its indicator
on these elements; the inverse sends `f` to `{i, j}` together with the elements
`i + 1 + t` with `f t = true`.  Both maps are monotone.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  have hij' : i.val ≤ j.val := hij
  have hj := j.isLt
  have hb : ∀ t : Fin (j.val - i.val - 1), i.val + 1 + t.val < n + 1 := by
    intro t
    have := t.isLt
    omega
  refine ⟨Equiv.toOrderIso
    { toFun := fun I t => decide ((⟨i.val + 1 + t.val, hb t⟩ : Fin (n + 1)) ∈ I.1)
      invFun := fun f => ⟨Finset.univ.filter (fun k : Fin (n + 1) => k = i ∨ k = j ∨
        ∃ t : Fin (j.val - i.val - 1), i.val + 1 + t.val = k.val ∧ f t = true), ?_⟩
      left_inv := ?_
      right_inv := ?_ } ?_ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩
    · intro k hk
      rcases (Finset.mem_filter.1 hk).2 with h | h | ⟨t, ht, -⟩
      · rw [h]
        exact ⟨le_rfl, hij⟩
      · rw [h]
        exact ⟨hij, le_rfl⟩
      · have := t.isLt
        exact ⟨Fin.le_def.2 (by omega), Fin.le_def.2 (by omega)⟩
  · intro I
    apply Subtype.ext
    apply Finset.ext
    intro k
    constructor
    · intro hk
      rcases (Finset.mem_filter.1 hk).2 with h | h | ⟨t, ht, hmem⟩
      · rw [h]
        exact I.2.1
      · rw [h]
        exact I.2.2.1
      · have hk' : (⟨i.val + 1 + t.val, hb t⟩ : Fin (n + 1)) = k := Fin.ext ht
        exact (congrArg (fun x => x ∈ I.1) hk').mp (of_decide_eq_true hmem)
    · intro hk
      obtain ⟨h1, h2⟩ := I.2.2.2 k hk
      by_cases e1 : k = i
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl e1⟩
      by_cases e2 : k = j
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl e2)⟩
      have h1' : i.val ≤ k.val := h1
      have h2' : k.val ≤ j.val := h2
      have n1 : k.val ≠ i.val := fun h => e1 (Fin.ext h)
      have n2 : k.val ≠ j.val := fun h => e2 (Fin.ext h)
      have hlt : k.val - i.val - 1 < j.val - i.val - 1 := by omega
      have hval : i.val + 1 + (k.val - i.val - 1) = k.val := by omega
      have e : (⟨i.val + 1 + (k.val - i.val - 1), hb ⟨k.val - i.val - 1, hlt⟩⟩ : Fin (n + 1)) = k :=
        Fin.ext hval
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨⟨k.val - i.val - 1, hlt⟩, hval,
        decide_eq_true ((congrArg (fun x => x ∈ I.1) e).mpr hk)⟩)⟩
  · intro f
    funext t
    have key : (⟨i.val + 1 + t.val, hb t⟩ : Fin (n + 1)) ∈
        Finset.univ.filter (fun k : Fin (n + 1) => k = i ∨ k = j ∨
          ∃ t : Fin (j.val - i.val - 1), i.val + 1 + t.val = k.val ∧ f t = true) ↔
        f t = true := by
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, (h | h | ⟨t', ht', hf⟩)⟩
        · have h' : i.val + 1 + t.val = i.val := congrArg Fin.val h
          omega
        · have h' : i.val + 1 + t.val = j.val := congrArg Fin.val h
          have := t.isLt
          omega
        · have h' : i.val + 1 + t'.val = i.val + 1 + t.val := ht'
          have htt : t' = t := Fin.ext (by omega)
          rw [← htt]
          exact hf
      · intro hf
        exact ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨t, rfl, hf⟩)⟩
    by_cases hft : f t = true
    · exact (decide_eq_true (key.2 hft)).trans hft.symm
    · exact (decide_eq_false (fun hp => hft (key.1 hp))).trans (eq_false_of_ne_true hft).symm
  · intro I J hIJ t
    have hsub : I.1 ⊆ J.1 := hIJ
    exact Bool.le_iff_imp.2 (fun h => decide_eq_true (hsub (of_decide_eq_true h)))
  · intro f g hfg
    refine Subtype.coe_le_coe.1 (fun k hk => ?_)
    rcases (Finset.mem_filter.1 hk).2 with h | h | ⟨t, ht, hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl h⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨t, ht, Bool.le_iff_imp.1 (hfg t) hf⟩)⟩
