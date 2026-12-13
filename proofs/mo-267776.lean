import OMAStatements.S_mo_267776
import Mathlib

/-!
Use the ideal comap to propagate stability. Left multiplication permutes the group sum, and averaging fixes invariant elements.
-/

open OMA.S_mo_267776 in
theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  have stable : ∀ g : G, ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F := by
    intro g
    have h : Ideal.span F ≤ Ideal.comap (ρ g).toRingEquiv.toRingHom (Ideal.span F) :=
      Ideal.span_le.mpr fun f hf => Ideal.subset_span (hF g f hf)
    exact fun _ hp => h hp
  have inv : ∀ p : R, ∀ g : G, ρ g (reynolds ρ p) = reynolds ρ p := by
    intro p g
    unfold reynolds
    rw [map_smul, map_sum]
    congr 1
    exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by
      change ρ g (ρ x p) = ρ (g * x) p
      rw [map_mul]
      rfl)
  have fixed : ∀ p : R, (∀ g : G, ρ g p = p) → reynolds ρ p = p := by
    intro p hp
    have h : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold reynolds
    simp only [hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ h, one_smul]
  refine ⟨stable, inv, fixed, fun p => fixed _ (inv p), ?_⟩
  intro p hp
  unfold reynolds
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun g _ => stable g p hp)
