import OMAStatements.S_mo_510493
import Mathlib

/-!
Injectivity reflects invariance of a preimage.
Average a lift over the group, scaling by the inverse of its cardinality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hu hf hg hi hs he
  refine ⟨fun a ha h => by rw [← hf, ha], ?_, ?_⟩
  · intro b hb
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := (he b).mp h
      exact ⟨a, fun t => hi ((hf t a).trans (hb t)), rfl⟩
    · rintro ⟨a, _, ha⟩
      exact (he b).mpr ⟨a, ha⟩
  · intro c hc
    obtain ⟨b, rfl⟩ := hs c
    obtain ⟨u, hu⟩ := hu
    refine ⟨(↑u⁻¹ : k) • ∑ t : G, t • b, ?_, ?_⟩
    · intro h
      rw [smul_comm h, Finset.smul_sum]
      simp_rw [← mul_smul]
      exact congrArg (fun y : B => (↑u⁻¹ : k) • y)
        (Equiv.sum_comp (Equiv.mulLeft h) (fun t => t • b))
    · rw [map_smul, map_sum]
      simp_rw [hg, hc]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← mul_smul,
        ← hu, Units.inv_mul, one_smul]
