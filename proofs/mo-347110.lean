import OMAStatements.S_mo_347110
import Mathlib

/-!
Induct on the list of point classes to prove trace invariance.
The restriction formula fixes the evaluation element.
-/

open OMA.S_mo_347110 in
theorem OMA.solution : type_of% @OMA.S_mo_347110.main := by
  intro G A B T H M P U V R cup ev m rest z add plus one cl tr a b t h act pt back tw unt extn hm ht hf hc he hz ha hp gen ta tp
  have inv : ∀ s w, tr (h s w) = tr w := by
    intro s w
    obtain ⟨l, rfl⟩ := gen w
    induction l with
    | nil => exact congrArg tr (hz s)
    | cons p l ih => rw [List.foldr_cons, ha, hp, ta, ta, tp, tp, ih]
  refine ⟨inv, ?_⟩
  intro s x y
  obtain ⟨f, fb, hr⟩ := hf s
  have fix : act s m = m := by
    apply extn
    intro w k
    rw [hr, hm, fb, ht, hm]
  have eq := he s m (cup x y)
  rw [fix] at eq
  rw [hc, ← eq, inv]
