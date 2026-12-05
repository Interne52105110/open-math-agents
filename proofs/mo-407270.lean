import OMAStatements.S_mo_407270
import Mathlib

/-!
Loops at the star of the one-object category of a monoid are the units of the monoid
(`Units.toAut`). For (1), a class is a unit of `Z / boundaries` iff it has a two-sided
inverse modulo boundaries. For (2), `f` induces a ring isomorphism `H0 A ≃+* H0 B`
(injective by the first hypothesis, surjective by the second), and we transport units.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_407270.main := by
  refine ⟨fun A => ⟨(Units.toAut (OMA.S_mo_407270.H0 A)).symm, fun a => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      have hu : IsUnit (OMA.S_mo_407270.cls A a) := hp ▸ Units.isUnit _
      obtain ⟨v, hv⟩ := hu
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : OMA.S_mo_407270.H0 A)
      have h1 : OMA.S_mo_407270.cls A (a * b - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hb, ← hv, Units.mul_inv, sub_self]
      have h2 : OMA.S_mo_407270.cls A (b * a - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hb, ← hv, Units.inv_mul, sub_self]
      obtain ⟨h, hh⟩ : a * b - 1 ∈ Set.range A.d := Ideal.Quotient.eq_zero_iff_mem.mp h1
      obtain ⟨k, hk⟩ : b * a - 1 ∈ Set.range A.d := Ideal.Quotient.eq_zero_iff_mem.mp h2
      exact ⟨b, h, k, hh, hk⟩
    · rintro ⟨b, h, k, hh, hk⟩
      have h1 : OMA.S_mo_407270.cls A a * OMA.S_mo_407270.cls A b = 1 := by
        have : OMA.S_mo_407270.cls A (a * b - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr ⟨h, hh⟩
        rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
      have h2 : OMA.S_mo_407270.cls A b * OMA.S_mo_407270.cls A a = 1 := by
        have : OMA.S_mo_407270.cls A (b * a - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr ⟨k, hk⟩
        rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
      exact ⟨Units.toAut _ ⟨OMA.S_mo_407270.cls A a, OMA.S_mo_407270.cls A b, h1, h2⟩,
        by rw [MulEquiv.symm_apply_apply]⟩
  · intro A B f hf hs
    let φ₀ : OMA.S_mo_407270.H0 A →+* OMA.S_mo_407270.H0 B :=
      Ideal.Quotient.lift (OMA.S_mo_407270.boundaries A)
        ((OMA.S_mo_407270.cls B).comp f) (fun x hx => by
          obtain ⟨k, hk⟩ := (hf x).mp hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨k, hk⟩)
    have hinj : Function.Injective φ₀ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy' : OMA.S_mo_407270.cls B (f a) = 0 := hy
      obtain ⟨k, hk⟩ : f a ∈ Set.range B.d := Ideal.Quotient.eq_zero_iff_mem.mp hy'
      obtain ⟨h, hh⟩ := (hf a).mpr ⟨k, hk⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨h, hh⟩
    have hsurj : Function.Surjective φ₀ := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, h, hh⟩ := hs b
      have hm : b - f x ∈ OMA.S_mo_407270.boundaries B := ⟨h, hh⟩
      exact ⟨OMA.S_mo_407270.cls A x, (Ideal.Quotient.eq.mpr hm).symm⟩
    let φ := RingEquiv.ofBijective φ₀ ⟨hinj, hsurj⟩
    refine ⟨(Units.toAut (OMA.S_mo_407270.H0 A)).symm.trans
      ((Units.mapEquiv φ.toMulEquiv).trans (Units.toAut (OMA.S_mo_407270.H0 B))),
      fun p a hp => ?_⟩
    change φ₀ (OMA.S_mo_407270.underlying A p) = _
    rw [hp]
    rfl
