import OMAStatements.S_mo_188329
import Mathlib

/-!
Finite type: Mathlib's `Algebra.FiniteType.of_span_eq_top_target`.
Finite: B is of finite type by the first part, and integral over A: for b in B and each r in a
finite spanning subset, b is killed in B_r by a monic polynomial p_r, so r^n p_r(b) = 0; the
product of the p_r is monic and kills b since its value is killed by a power of every r.
Noetherian: every ideal is finitely generated, checked on the localizations.
Reduced: a nilpotent element vanishes in every B_r, hence is killed by powers of all r.
Pullback: a subring of a product of reduced rings is reduced.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  refine ⟨?_, ?_, fun {B} _ s hs => ⟨?_, ?_⟩, ?_⟩
  · intro A B _ _ _ s hs H
    exact Algebra.FiniteType.of_span_eq_top_target s hs fun x hx => H ⟨x, hx⟩
  · intro A B _ _ _ s hs H
    have hft : Algebra.FiniteType A B := Algebra.FiniteType.of_span_eq_top_target s hs
      fun x hx => by
        have := H ⟨x, hx⟩
        infer_instance
    obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    have hint : Algebra.IsIntegral A B := by
      constructor
      intro b
      have key : ∀ r : t, ∃ p : Polynomial A, p.Monic ∧
          ∃ n : ℕ, (r : B) ^ n * Polynomial.aeval b p = 0 := by
        intro r
        have hfin := H ⟨r.1, hts r.2⟩
        obtain ⟨p, hp, hpe⟩ :=
          Algebra.IsIntegral.isIntegral (R := A) (algebraMap B (Localization.Away r.1) b)
        rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply,
          IsLocalization.map_eq_zero_iff (Submonoid.powers r.1) (Localization.Away r.1)] at hpe
        obtain ⟨⟨_, n, rfl⟩, hn⟩ := hpe
        exact ⟨p, hp, n, hn⟩
      choose p hp n hn using key
      refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ fun i _ => hp i, ?_⟩
      rw [← Polynomial.aeval_def, map_prod]
      have hz : (∏ i, Polynomial.aeval b (p i)) ∈ (⊥ : Submodule B B) := by
        classical
        refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (t : Set B) ht _
          fun r => ⟨n ⟨r.1, r.2⟩, ?_⟩
        rw [Submodule.mem_bot, smul_eq_mul,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨r.1, r.2⟩ : t)),
          ← mul_assoc, hn ⟨r.1, r.2⟩, zero_mul]
      simpa using hz
    exact Algebra.IsIntegral.finite
  · intro H
    refine ⟨fun I => ?_⟩
    refine Ideal.fg_of_localizationSpan s hs fun g => ?_
    have := H g
    exact IsNoetherian.noetherian _
  · intro H
    refine ⟨fun x hx => ?_⟩
    have hx0 : x ∈ (⊥ : Submodule B B) := by
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs x fun r => ?_
      have h0 : algebraMap _ (Localization.Away r.1) x = 0 := by
        have := H r
        exact IsReduced.eq_zero _ (hx.map _)
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers r.1) (Localization.Away r.1) x).mp h0
      exact ⟨n, by rw [Submodule.mem_bot, smul_eq_mul]; exact hn⟩
    simpa using hx0
  · intro B C D _ _ _ _ _ f g
    exact isReduced_of_injective (OMA.S_mo_188329.ringPullback f g).subtype Subtype.val_injective
