import OMAStatements.S_mo_104584
import Mathlib

/-!
Faithful flatness embeds the ideal lattice into that of the field. Apply Zariski’s lemma to each subalgebra and transfer algebraicity along its inclusion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A fg flat cover
  have hf (i : ι) : IsField (A i) := by
    have := flat i
    have inj := Ideal.map_injective_of_faithfullyFlat (A := A i) (B := F)
    by_contra hn
    obtain ⟨I, hb, ht⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hn
    rcases eq_bot_or_eq_top (I.map (algebraMap (A i) F)) with h | h
    · exact hb.ne' (inj (h.trans Ideal.map_bot.symm))
    · exact ht.ne (inj (h.trans (Ideal.map_top _).symm))
  refine ⟨hf, ⟨?_⟩⟩
  intro x
  obtain ⟨i, hi⟩ := cover x
  let _ := (hf i).toField
  have := (A i).fg_iff_finiteType.mp (fg i)
  have := finite_of_finite_type_of_isJacobsonRing k (A i)
  exact IsAlgebraic.algHom (A i).val (Algebra.IsAlgebraic.isAlgebraic (⟨x, hi⟩ : A i))
