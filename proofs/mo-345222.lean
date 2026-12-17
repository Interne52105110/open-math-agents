import OMAStatements.S_mo_345222
import Mathlib

/-!
Lift the difference through the kernel and correct the chosen lift by a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345222.main := by
  intro A B C D E R zb zc add neg j j' p c c' q ud ue sd se hp hc hc' hz ha hd hi hn he hq hu hqu hcs hqs hse hsub
  constructor
  · intro a e
    constructor
    · intro h
      have eq := he _ _ h
      obtain ⟨d,hd'⟩ := hc a (by rw [← hp, eq, hz])
      obtain ⟨r,hr⟩ := hu (se (q d) e) (by rw [hse, hq, hd', h])
      exact ⟨sd d (ud r), (hcs d r).trans hd', by rw [hqs, hqu, ← hr, hsub]⟩
    · rintro ⟨d,rfl,rfl⟩
      rw [hq, hn]
  · intro b
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨e,he'⟩ := hc' _ (hd a b h)
      exact ⟨a,e,by rw [he', hi]⟩
    · rintro ⟨a,e,rfl⟩
      exact ⟨a,ha a e⟩
