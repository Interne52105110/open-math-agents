import OMAStatements.S_arxiv_2104_01251
import Mathlib

/-!
If a common extension exists, both representations send the meridian to the image of the base
element, so they agree on it. Conversely, since the meridian generates the amalgamating group,
agreement on the meridian means that the two representations agree on the whole amalgamating
group, and the universal property of the pushout gives the extension. The longitude of the sum is
then sent to a product of two upper triangular matrices, whose lower left entry vanishes and whose
upper left entry is the product of the two upper left entries.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, -⟩
    have e : ∀ i, ρ i (a i μ) = R (Monoid.PushoutI.base a μ) := by
      intro i
      rw [← hR i, MonoidHom.comp_apply, Monoid.PushoutI.of_apply_eq_base]
    rw [e false, e true]
  · intro heq
    have hcomp : ∀ i, (ρ i).comp (a i) = (ρ false).comp (a false) := by
      intro i
      cases i with
      | false => rfl
      | true =>
        ext c
        obtain ⟨k, rfl⟩ := hμ c
        simp only [MonoidHom.comp_apply, map_zpow]
        rw [heq]
    refine ⟨Monoid.PushoutI.lift ρ ((ρ false).comp (a false)) hcomp, ?_, ?_⟩
    · intro i
      ext g
      rw [MonoidHom.comp_apply, Monoid.PushoutI.lift_of]
    · rw [map_mul, Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_of, Monoid.PushoutI.lift_base]
      obtain ⟨hf1, hf2, hf3, hf4⟩ := h false
      obtain ⟨ht1, -, ht3, -⟩ := h true
      unfold OMA.S_arxiv_2104_01251.peripheralEigenpair
      refine ⟨?_, hf2, ?_, hf4⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hf1, ht1]
        ring
      · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hf3, ht3,
          ht1]
        ring
