import OMAStatements.S_mo_366586
import Mathlib

/-!
Use exactness elementwise. In positive degrees the outer terms vanish, and in degree zero surjectivity makes the next map zero.
-/

open OMA.S_mo_366586 in
theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro X N Q _ _ _ a b d hab hbd hda hq
  have sur (i : ℕ) (hi : 1 ≤ i) : Function.Surjective (a i) := by
    intro x
    change x ∈ (a i).range
    rw [hab]
    exact (hq i hi).elim _ _
  have inj (hs : Function.Surjective (a 0)) : Function.Injective (d 0) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, ← hbd]
    apply eq_bot_iff.mpr
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ (a 0).range := hs x
    rw [hab] at hx
    exact hx
  refine ⟨?_, fun hs => ⟨inj hs, sur 1 le_rfl, (hda 0).symm⟩, ?_⟩
  · rintro (_ | i) hi
    · omega
    refine ⟨?_, sur _ (by omega)⟩
    rw [← AddMonoidHom.ker_eq_bot_iff, ← hda]
    apply eq_bot_iff.mpr
    rintro _ ⟨x, rfl⟩
    rw [(hq i (by omega)).elim x 0, map_zero]
    exact AddSubgroup.zero_mem _
  · intro hs hn ht
    have sd : Function.Surjective (d 0) := by
      intro x
      change x ∈ (d 0).range
      rw [hda]
      exact hn.elim _ _
    refine ⟨⟨inj hs, sd⟩, ?_⟩
    intro ha
    obtain ⟨x, y, hxy⟩ := ht.exists_pair_ne
    exact hxy (inj hs (ha (hn.elim _ _)))
