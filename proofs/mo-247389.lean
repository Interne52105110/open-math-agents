import OMAStatements.S_mo_247389
import Mathlib

/-!
The image of the maximal ideal is nilpotent in each quotient.
A map descends precisely when it kills the corresponding power.
-/

open OMA.S_mo_247389 IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hI : thick R n ≠ ⊤ := by
      apply ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      exact Ideal.pow_le_self (Nat.succ_ne_zero n)
    have : Nontrivial (R ⧸ thick R n) := Ideal.Quotient.nontrivial_iff.mpr hI
    have hl := IsLocalRing.of_surjective' (Ideal.Quotient.mk (thick R n)) Ideal.Quotient.mk_surjective
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk (thick R n)) Ideal.Quotient.mk_surjective
    have eq : (maximalIdeal R).map (Ideal.Quotient.mk (thick R n)) =
        maximalIdeal (R ⧸ thick R n) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr (le_maximalIdeal hI)]
    refine ⟨(isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr ⟨n+1, ?_⟩, hl⟩
    rw [← eq, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  · intro A _ _ _
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.zero_eq_bot] at hn
    exact ⟨n, bot_unique ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn.le)⟩
  · intro A _ _ _ n hn f
    constructor
    · intro h
      have e : Ideal.map f (thick R n) = ⊥ := by
        unfold thick
        rw [Ideal.map_pow]
        exact bot_unique ((Ideal.pow_right_mono h _).trans hn.le)
      rw [Ideal.map_eq_bot_iff_le_ker] at e
      refine ⟨Ideal.Quotient.liftₐ _ f (fun _ hx => e hx), rfl, ?_⟩
      intro g hg
      apply AlgHom.ext
      intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (thick R n) x
      exact DFunLike.congr_fun hg x
    · rintro ⟨g,hg,_⟩
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      apply (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem (n+1)
      rw [← map_pow, ← hg, AlgHom.comp_apply]
      have e : Ideal.Quotient.mkₐ k (thick R n) (x^(n+1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx _)
      rw [e, map_zero]
      exact zero_mem _
  · intros
    rfl
