import OMAStatements.S_mo_234413
import Mathlib

/-!
Take shortest words using the natural infimum. Reverse and invert,
concatenate, or conjugate the letters to obtain the desired bounds.
-/

open OMA.S_mo_234413 in
theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G _ S hi hc hg
  have best (g : G) : ∃ l : List G, l.length = wordNorm S g ∧
      (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    obtain ⟨l, hl, e⟩ := hg g
    apply Nat.sInf_mem (s := {n | ∃ l : List G, l.length = n ∧
      (∀ x ∈ l, x ∈ S) ∧ l.prod = g})
    exact ⟨_, l, rfl, hl, e⟩
  have bound (g : G) (l : List G) (h : ∀ x ∈ l, x ∈ S) (e : l.prod = g) :
      wordNorm S g ≤ l.length := Nat.sInf_le ⟨l, rfl, h, e⟩
  have inv (g : G) : wordNorm S g⁻¹ ≤ wordNorm S g := by
    obtain ⟨l, hl, hs, rfl⟩ := best g
    rw [← hl, List.prod_inv_reverse]
    refine le_trans (bound _ _ ?_ rfl) (by simp)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hi a (hs a ha)
  have conj (g h : G) : wordNorm S (h * g * h⁻¹) ≤ wordNorm S g := by
    obtain ⟨l, hl, hs, rfl⟩ := best g
    rw [← hl]
    refine le_trans (bound _ (l.map (MulAut.conj h)) ?_ ?_) (by simp)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hc a (hs a ha) h
    · exact (map_list_prod (MulAut.conj h) l).symm
  refine ⟨?_, fun g => le_antisymm (inv g) (by simpa using inv g⁻¹), ?_, ?_⟩
  · intro g
    constructor
    · intro h
      obtain ⟨l, hl, _, rfl⟩ := best g
      have e := List.length_eq_zero_iff.mp (hl.trans h)
      rw [e, List.prod_nil]
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (bound 1 [] (by simp) rfl)
  · intro g h
    obtain ⟨l, hl, hs, rfl⟩ := best g
    obtain ⟨m, hm, ht, rfl⟩ := best h
    refine le_trans (bound _ (l ++ m) ?_ (List.prod_append)) (by simp [hl, hm])
    exact fun x hx => (List.mem_append.mp hx).elim (hs x) (ht x)
  · intro g h
    apply le_antisymm (conj g h)
    simpa [mul_assoc] using conj (h * g * h⁻¹) h⁻¹
