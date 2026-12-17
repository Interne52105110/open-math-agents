import OMAStatements.S_mo_166193
import Mathlib

/-!
A nonzero expansion contains a nonzero term. Each factor contributes at least one to its degree.
-/

open OMA.S_mo_166193 in
theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K z add deg bad rank det terms factors hz hd hr ht hf
  have bound (hb : ∀ i, bad i ≠ []) (q : Q) : rank q ≤ det q := by
    have pos (i : I) : 1 ≤ deg i := by
      have h := hd i
      cases e : bad i with
      | nil => exact (hb i e).elim
      | cons j l =>
        rw [e, sum] at h
        omega
    have lower (l : List I) : l.length ≤ sum deg l := by
      induction l with
      | nil => exact le_rfl
      | cons i l ih =>
        rw [List.length_cons, sum]
        have := pos i
        omega
    have get (l : List K) (h : expand add z l ≠ z) : ∃ t ∈ l, t ≠ z := by
      induction l with
      | nil => exact (h rfl).elim
      | cons t l ih =>
        by_cases e : t = z
        · obtain ⟨u,hu,hu'⟩ := ih (by intro eq; apply h; rw [expand,e,eq,hz])
          exact ⟨u,List.mem_cons_of_mem _ hu,hu'⟩
        · exact ⟨t,by simp,e⟩
    obtain ⟨t,hm,hn⟩ := get _ (ht q)
    obtain ⟨hl,w,hw⟩ := hf q t hm hn
    have := lower (factors q t)
    omega
  refine ⟨bound, ?_⟩
  intro hall
  constructor
  · intro h i e
    obtain ⟨q,hq⟩ := hall i
    have hdeg := hd i
    rw [e,sum] at hdeg
    have := h q
    omega
  · exact fun hb q => lt_of_lt_of_le (hr q) (bound hb q)
