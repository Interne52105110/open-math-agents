import OMAStatements.S_mo_360141
import Mathlib

/-!
Clear denominators: every polynomial over the fraction ring K becomes integral after multiplying
by a nonzero constant, and every element of the extended ideal P K[X] has such a multiple coming
from P. Injectivity of R[X] → K[X] then transfers all identities back to R[X].
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  intro R _ _ P f hP hmap
  have hinj : Function.Injective (mapRingHom (algebraMap R (FractionRing R))) := by
    rw [coe_mapRingHom]
    exact Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  have hC : ∀ a : R, mapRingHom (algebraMap R (FractionRing R)) (C a)
      = C (algebraMap R (FractionRing R) a) := fun a => by
    rw [coe_mapRingHom, map_C]
  have hne : ∀ a : R, a ≠ 0 → algebraMap R (FractionRing R) a ≠ 0 := fun a ha =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr ha
  have D1 : ∀ h : (FractionRing R)[X], ∃ b : R, b ≠ 0 ∧ ∃ h' : R[X],
      mapRingHom (algebraMap R (FractionRing R)) h'
        = C (algebraMap R (FractionRing R) b) * h := by
    intro h
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
    refine ⟨b, nonZeroDivisors.ne_zero hbM,
      IsLocalization.integerNormalization (nonZeroDivisors R) h, ?_⟩
    rw [coe_mapRingHom, hb, Algebra.smul_def, Polynomial.algebraMap_apply]
  have D2 : ∀ z ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P, ∃ a : R, a ≠ 0 ∧
      ∃ p ∈ P, mapRingHom (algebraMap R (FractionRing R)) p
        = C (algebraMap R (FractionRing R) a) * z := by
    intro z hz
    have hz' : z ∈ Submodule.span (FractionRing R)[X]
        (mapRingHom (algebraMap R (FractionRing R)) '' (P : Set R[X])) := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨1, one_ne_zero, p, hp, by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, ha₁, p₁, hp₁, e₁⟩ := hx
      obtain ⟨a₂, ha₂, p₂, hp₂, e₂⟩ := hy
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, C a₂ * p₁ + C a₁ * p₂,
        P.add_mem (P.mul_mem_left _ hp₁) (P.mul_mem_left _ hp₂), ?_⟩
      rw [map_add, map_mul, map_mul, e₁, e₂, hC, hC, map_mul, C_mul]
      ring
    | smul h x _ hx =>
      obtain ⟨a₁, ha₁, p₁, hp₁, e₁⟩ := hx
      obtain ⟨b, hb, h', e⟩ := D1 h
      refine ⟨b * a₁, mul_ne_zero hb ha₁, h' * p₁, P.mul_mem_left _ hp₁, ?_⟩
      rw [map_mul, e, e₁, map_mul, C_mul, smul_eq_mul]
      ring
  have hfmem : mapRingHom (algebraMap R (FractionRing R)) f
      ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P := by
    rw [hmap, coe_mapRingHom]
    exact Ideal.mem_span_singleton_self _
  have part2 : ∃ a : R, a ≠ 0 ∧ C a * f ∈ P := by
    obtain ⟨a, ha, p, hp, e⟩ := D2 _ hfmem
    refine ⟨a, ha, ?_⟩
    have : p = C a * f := hinj (by rw [e, map_mul, hC])
    rwa [← this]
  refine ⟨fun g => ⟨?_, ?_⟩, part2, ?_⟩
  · rintro ⟨a, ha, hag⟩
    have h1 := Ideal.mem_map_of_mem (mapRingHom (algebraMap R (FractionRing R))) hag
    rw [hmap, Ideal.mem_span_singleton'] at h1
    obtain ⟨h, eh⟩ := h1
    rw [map_mul, hC, coe_mapRingHom] at eh
    have hu : C (algebraMap R (FractionRing R) a)⁻¹ * C (algebraMap R (FractionRing R) a) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (hne a ha), C_1]
    obtain ⟨b, hb, h', e⟩ := D1 (h * C (algebraMap R (FractionRing R) a)⁻¹)
    refine ⟨b, hb, Ideal.mem_span_singleton'.mpr ⟨h', hinj ?_⟩⟩
    rw [map_mul, e, map_mul, hC, coe_mapRingHom]
    linear_combination (C (algebraMap R (FractionRing R) b)
      * C (algebraMap R (FractionRing R) a)⁻¹) * eh
      + (C (algebraMap R (FractionRing R) b) * g.map (algebraMap R (FractionRing R))) * hu
  · rintro ⟨b, hb, hbg⟩
    obtain ⟨h, eh⟩ := Ideal.mem_span_singleton'.mp hbg
    obtain ⟨a, ha, haf⟩ := part2
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have : C (a * b) * g = (C a * f) * h := by
      rw [C_mul, mul_assoc, ← eh]
      ring
    rw [this]
    exact P.mul_mem_right _ haf
  · intro hprime
    apply le_antisymm
    · rw [← hmap]
      exact Ideal.le_comap_map
    · intro g hg
      rw [Ideal.mem_comap, ← hmap] at hg
      obtain ⟨a, ha, p, hp, e⟩ := D2 _ hg
      have : p = C a * g := hinj (by rw [e, map_mul, hC])
      rw [this] at hp
      rcases hprime.mem_or_mem hp with h | h
      · have h2 : a ∈ Ideal.comap C P := h
        rw [hP, Ideal.mem_bot] at h2
        exact absurd h2 ha
      · exact h
