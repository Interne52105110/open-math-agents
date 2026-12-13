import OMAStatements.S_mo_468034
import Mathlib

/-!
Subtract valuations using the group quotient. Expand the pullback one slot at a time,
discarding the term that repeats the first basis vector. Factor both cyclic scalars.
-/

open OMA.S_mo_468034 in
theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro X Y G _ s x y K P Q hy hs hker hp ⟨W, ⟨a, ha⟩, hw⟩
    have sub (D : Y) (u v : G) : y D (u / v) = y D u - y D v := by
      have h := hy D (u / v) v
      rw [div_mul_cancel] at h
      omega
    refine ⟨fun u v => ⟨v / u, fun D => ?_⟩, ⟨fun D => W D - P D, ?_, a, ?_⟩, ?_⟩
    · rw [sub]
      ring
    · rintro _ ⟨i, rfl⟩
      exact sub_eq_zero.mpr ((hw i).trans (hp i).symm)
    · intro D
      rw [← ha]
      ring
    · rintro E F he hf ⟨b,hb⟩ ⟨c,hc⟩
      have h := hker (b / c) (by
        intro i
        rw [← hs, sub, ← hb, ← hc, he _ ⟨i,rfl⟩, hf _ ⟨i,rfl⟩, sub_self])
      funext D
      specialize h D
      rw [sub, ← hb, ← hc] at h
      omega
  · rintro R _ d hd ω u ⟨ha, hm, hz⟩
    let o : Fin d := ⟨0, hd⟩
    let M (S : Finset (Fin d)) := fun j => if j ∈ S then blowupPullback u j else stdBasis d j
    have H (S : Finset (Fin d)) (h : o ∉ S) :
        ω (M S) = u o ^ S.card * ω (stdBasis d) := by
      induction S using Finset.induction_on with
      | empty => simp [M]
      | @insert i S hi ih =>
        have hoi : o ≠ i := fun e => h (Finset.mem_insert.mpr (.inl e))
        have hs : o ∉ S := fun e => h (Finset.mem_insert.mpr (.inr e))
        have hn : i.val ≠ 0 := fun e => hoi (Fin.ext e.symm)
        have eq : M (insert i S) = updateSlot (M S) i
            (vecAdd (vecSmul (u i) (stdBasis d o)) (vecSmul (u o) (stdBasis d i))) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [M, updateSlot, blowupPullback, hn, o]
          · simp [M, updateSlot, hj]
        have rep : ω (updateSlot (M S) i (stdBasis d o)) = 0 := by
          apply hz _ o i hoi
          simp [updateSlot, hoi, M, hs]
        have keep : updateSlot (M S) i (stdBasis d i) = M S := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [updateSlot, M, hi]
          · simp [updateSlot, hj]
        rw [eq, ha, hm, hm, rep, keep, ih hs, Finset.card_insert_of_notMem hi, pow_succ]
        ring
    have eq : blowupPullback u = M (Finset.univ.erase o) := by
      funext j
      by_cases hj : j = o
      · subst j
        simp [M, blowupPullback, o]
      · simp [M, hj]
    rw [eq, H _ (Finset.notMem_erase _ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · rintro R M N _ _ a b η h ⟨hl,hr,hz⟩ ⟨g,hg⟩ x y
    obtain ⟨r,rfl⟩ := hg x
    obtain ⟨s,rfl⟩ := hg y
    rw [hl, hr, hz, h, h]
