import OMAStatements.S_mo_406386
import Mathlib

/-!
The entry with `t = ∅` and `s = {i}` is exactly `f i`, so if all entries vanish modulo `m` then
every `f i` lies in `m`. Conversely every entry is a sum of multiples of the `f i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    have h1 := h ∅ {i}
    have e : OMA.S_mo_406386.koszulEntry f ∅ {i} = f i := by
      unfold OMA.S_mo_406386.koszulEntry
      have hfil : (({i} : Finset (Fin n)).filter (· < i)) = ∅ := by
        rw [Finset.filter_singleton, if_neg (lt_irrefl i)]
      rw [Finset.sum_singleton, if_pos (Finset.erase_singleton i), hfil, Finset.card_empty,
        pow_zero, one_mul]
    rw [e] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro h t s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold OMA.S_mo_406386.koszulEntry
    refine Ideal.sum_mem _ fun i _ => ?_
    split_ifs
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact Ideal.zero_mem _
