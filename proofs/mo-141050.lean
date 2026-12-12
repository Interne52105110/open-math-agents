import OMAStatements.S_mo_141050
import Mathlib

/-!
Embed fractions of fixed elements in the ambient fraction field. Integrality gives an ambient ring element, and cancelling the fixed denominator shows that it is fixed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141050.main := by
  intro A G _ _ _ _ _
  let B := FixedPoints.subring A G
  let _ : Algebra B (FractionRing A) := ((algebraMap A (FractionRing A)).comp B.subtype).toAlgebra
  have hi : Function.Injective (algebraMap B (FractionRing A)) :=
    (IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective
  let f : FractionRing B →ₐ[B] FractionRing A :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId B (FractionRing A)) hi
  change IsIntegrallyClosed B
  apply (isIntegrallyClosed_iff (FractionRing B)).mpr
  intro x hx
  have hfx : IsIntegral A (f x) :=
    IsIntegral.map_of_comp_eq B.subtype f.toRingHom
      (RingHom.ext fun b => (f.commutes b).symm) hx
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hfx
  have hab : a ∈ B := by
    obtain ⟨b, c, hc, he⟩ := IsFractionRing.div_surjective B x
    rw [← he, map_div₀, f.commutes, f.commutes] at ha
    have hc' : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hmul : a * c.val = b.val := by
      apply IsFractionRing.injective A (FractionRing A)
      rw [map_mul]
      exact (eq_div_iff (show algebraMap B (FractionRing A) c ≠ 0 from fun h => hc' (hi (h.trans (map_zero _).symm)))).mp ha
    change ∀ g : G, g • a = a
    intro g
    apply mul_right_cancel₀ (show c.val ≠ 0 from fun h => hc' (Subtype.ext h))
    have hg : g • c.val = c.val := c.property g
    have hb : g • b.val = b.val := b.property g
    have heq := congrArg (fun z : A => g • z) hmul
    rw [smul_mul', hg, hb] at heq
    exact heq.trans hmul.symm
  refine ⟨⟨a, hab⟩, f.injective ?_⟩
  exact (f.commutes (⟨a, hab⟩ : B)).trans ha
