import OMAStatements.S_mo_471923
import Mathlib

/-!
Every equalizing arrow factors through the split mono using its retraction.
For the lifting property, cancel the epi and use the equalizer universal property.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C _
  constructor
  · intro X Y i _
    exact ⟨by simp, ⟨isSplitMonoEqualizes i⟩⟩
  · rintro X Y Z i f g h ⟨hl⟩
    have hm : Mono i := mono_of_isLimit_fork hl
    refine ⟨hm, ?_⟩
    intro A B e _ u v hv
    have he : v ≫ f = v ≫ g := by
      rw [← cancel_epi e, ← Category.assoc, ← Category.assoc, hv, Category.assoc, Category.assoc, h]
    obtain ⟨d, hd⟩ := Fork.IsLimit.lift' hl v he
    change d ≫ i = v at hd
    refine ⟨d, ⟨?_, hd⟩, fun d' hd' => (cancel_mono i).mp (hd'.2.trans hd.symm)⟩
    rw [← cancel_mono i, Category.assoc, hd, hv]
