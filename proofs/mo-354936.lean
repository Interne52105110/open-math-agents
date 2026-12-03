import OMAStatements.S_mo_354936
import Mathlib

/-!
Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
Forward: take the residues of the bijection `d` as `u`, `v`; then `d` itself is an injective
system of representatives. Backward: Hall gives an injective choice `f` of compatible integers,
which is a bijection since both sides have `n + m` elements, and compatibility means that the
residues of `f` are exactly `u` and `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m _ _ _ A hA P Q vanish
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p), fun i => ((d (.inr i)).val : ZMod q), h1, h2, ?_⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    refine ⟨d, d.injective, ?_⟩
    intro i
    simp only [OMA.S_mo_354936.choices, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases i with i | i <;> rfl
  · rintro ⟨u, v, h1, h2, hall⟩
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective] at hall
    obtain ⟨f, hf, hfm⟩ := hall
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hf, ?_⟩
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hA]
    have key : ∀ i, OMA.S_mo_354936.compatible u v i (f i).val := fun i => by
      have := hfm i
      simp only [OMA.S_mo_354936.choices, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
    · have hu : (fun i => (((Equiv.ofBijective f hbij) (.inl i)).val : ZMod p)) = u :=
        funext fun i => key (.inl i)
      rw [hu]
      exact h1
    · have hv : (fun i => (((Equiv.ofBijective f hbij) (.inr i)).val : ZMod q)) = v :=
        funext fun i => key (.inr i)
      rw [hv]
      exact h2
