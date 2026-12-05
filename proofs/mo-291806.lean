import OMAStatements.S_mo_291806
import Mathlib

/-!
The map g is the restriction of f to the unit balls. The induced map on the quotients is injective
since f is an isometry (a quotient a / p of norm at most 1 maps to one), and surjective by density
of f together with the ultrametric inequality: any b in B is congruent modulo g p to the image of
some x in F with f x close to b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291806.main := by
  intro F E _ _ _ f hf hd A B hA hB p hp
  obtain ⟨g, hg⟩ : ∃ g : A →+* B, ∀ a : A, (g a : E) = f a :=
    ⟨(f.comp A.subtype).codRestrict B (fun a => (hB _).mpr (by
      rw [RingHom.comp_apply, hf]; exact (hA _).mp a.2)), fun _ => rfl⟩
  have hp1 : ‖(p : F)‖ ≤ 1 := (hA _).mp p.2
  have hp0 : 0 < ‖(p : F)‖ := norm_pos_iff.mpr hp
  have hfp : f p ≠ 0 := by
    rw [← norm_pos_iff, hf]; exact hp0
  have H : Ideal.span {p} ≤ (Ideal.span {g p}).comap g := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)
  have hinj : Function.Injective (Ideal.quotientMap (Ideal.span {g p}) g H) := by
    apply Ideal.quotientMap_injective'
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, hc⟩ := ha
    have hc' : (c : E) * f p = f a := by
      rw [← hg, ← hg]; exact congrArg Subtype.val hc
    have hx : (a : F) / p ∈ A := by
      rw [hA, ← hf, map_div₀, ← hc', mul_div_cancel_right₀ _ hfp]
      exact (hB _).mp c.2
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨_, hx⟩, Subtype.ext (div_mul_cancel₀ _ hp)⟩
  have hsurj : Function.Surjective (Ideal.quotientMap (Ideal.span {g p}) g H) := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hd.exists_dist_lt (b : E) hp0
    rw [dist_eq_norm] at hx
    have hb : ‖(b : E)‖ ≤ 1 := (hB _).mp b.2
    have hxA : x ∈ A := by
      rw [hA, ← hf]
      calc ‖f x‖ = ‖(b : E) + -((b : E) - f x)‖ := congrArg norm (by abel)
        _ ≤ max ‖(b : E)‖ ‖-((b : E) - f x)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := by rw [norm_neg]; exact max_le hb (hx.le.trans hp1)
    have hc : (f x - b) / f p ∈ B := by
      rw [hB, norm_div, hf, div_le_one₀ hp0, norm_sub_rev]
      exact hx.le
    refine ⟨Ideal.Quotient.mk _ ⟨x, hxA⟩, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    show (f x - b) / f p * (g p : E) = (g ⟨x, hxA⟩ : E) - b
    rw [hg, hg]
    exact div_mul_cancel₀ _ hfp
  refine ⟨g, RingEquiv.ofBijective _ ⟨hinj, hsurj⟩, hg, fun a => ?_⟩
  exact Ideal.quotientMap_mk (H := H)
