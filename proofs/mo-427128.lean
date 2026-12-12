import OMAStatements.S_mo_427128
import Mathlib

/-!
Extend the second map along the first. Essentiality makes this extension
monic, so it admits a retraction. The retraction is itself monic by
essentiality of the second map, and hence is an inverse.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_427128.main := by
  intro C _ X I J f g hf hg i j
  have mf : Mono f := hf.1
  obtain ⟨a, ha⟩ := j.factors g f
  have ma : Mono a := hf.2 a (by rw [ha]; exact hg.1)
  obtain ⟨b, hb⟩ := i.factors (𝟙 I) a
  have mb : Mono b := hg.2 b (by rw [← ha, Category.assoc, hb, Category.comp_id]; exact mf)
  have he : b ≫ a = 𝟙 J := by
    apply (cancel_mono b).mp
    rw [Category.assoc, hb, Category.comp_id, Category.id_comp]
  exact ⟨⟨a, b, hb, he⟩, ha⟩
