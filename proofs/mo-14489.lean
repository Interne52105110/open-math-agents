import OMAStatements.S_mo_14489
import Mathlib

/-!
Adding an element of the jet ideal to a generator does not change the jet, and high powers
of y lie in the jet ideal. For modules, equality of jets gives I n + K = J + K for the jet
ideal K, and the restricted relation submodules then agree modulo K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_14489.main := by
  refine ⟨?_, ?_⟩
  · intro k _ x y
    have hy : ∀ m e : ℕ, m ≤ e → y ^ e ∈ OMA.S_mo_14489.jetIdeal k m := by
      intro m e hme
      have h1 : y ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
          Set (OMA.S_mo_14489.Plane k)) := Ideal.subset_span (by simp [y])
      exact Ideal.pow_le_pow_right hme (Ideal.pow_mem_pow h1 e)
    have hj : ∀ (m : ℕ) (f g : OMA.S_mo_14489.Plane k), g ∈ OMA.S_mo_14489.jetIdeal k m →
        OMA.S_mo_14489.jet k m (Ideal.span {f + g}) =
          OMA.S_mo_14489.jet k m (Ideal.span {f}) := by
      intro m f g hg
      unfold OMA.S_mo_14489.jet
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr hg, add_zero]
    refine ⟨fun m => ⟨m, fun n hn => hj m _ _ (hy m (n + 1) (by omega))⟩,
      fun m => ⟨m + 1, fun n hn => hj m _ _ (hy m (n - 1) (by omega))⟩⟩
  · intro k _ I J hIJ M _ _ L m
    obtain ⟨N, hN⟩ := hIJ m
    refine ⟨N, fun n hn => ?_⟩
    have h : (I n).map (Ideal.Quotient.mk (OMA.S_mo_14489.jetIdeal k m)) =
        J.map (Ideal.Quotient.mk (OMA.S_mo_14489.jetIdeal k m)) := hN n hn
    have hsup : I n ⊔ OMA.S_mo_14489.jetIdeal k m = J ⊔ OMA.S_mo_14489.jetIdeal k m := by
      have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk (OMA.S_mo_14489.jetIdeal k m))) h
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h2
      exact h2
    simp only [OMA.S_mo_14489.restrictRelations]
    rw [sup_assoc, sup_assoc, ← Submodule.sup_smul, ← Submodule.sup_smul, hsup]
