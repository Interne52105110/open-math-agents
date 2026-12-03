import OMAStatements.S_mo_60836
import Mathlib

/-!
Work in the quotient `Q = F ⧸ γ₃`. Images of elements of `γ₂ = ⁅⊤, ⊤⁆` are central in `Q`,
since `⁅u, g⁆ ∈ ⁅γ₂, ⊤⁆ = γ₃`. If `c` is central and `y x = x y c`, then
`(x y)^3 = x^3 y^3 c^3`. Both commutators `b⁻¹a⁻¹ba` and `bab⁻¹a⁻¹` lie in `γ₂` and satisfy
`b a = a b c` in `Q`, so `g₃ := (a^3 b^3 c^3)⁻¹ (a b)^3` maps to `1`, i.e. lies in `γ₃`.
-/

open OMA.S_mo_60836 in
open commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_60836.main := by
  have : ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2).Normal := inferInstance
  set N := (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2
  let φ := QuotientGroup.mk' N
  have hcen : ∀ u ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1,
      ∀ g : FreeGroup (Fin 2) ⧸ N, φ u * g = g * φ u := by
    intro u hu g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
    have h : ⁅u, g⁆ ∈ N := Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
    have h1 : φ ⁅u, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
      mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have hmem : ∀ x y : FreeGroup (Fin 2),
      ⁅x, y⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1 := fun x y =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have key : ∀ x y c : FreeGroup (Fin 2) ⧸ N, (∀ g, c * g = g * c) → y * x = x * y * c →
      (x * y) ^ 3 = x ^ 3 * y ^ 3 * c ^ 3 := by
    intro x y c hc hyx
    calc (x * y) ^ 3 = x * (y * x) * (y * x) * y := by rw [pow_three]; group
      _ = x * (x * y * c) * (x * y * c) * y := by rw [hyx]
      _ = x * x * y * (c * (x * y * c * y)) := by group
      _ = x * x * y * ((x * y * c * y) * c) := by rw [hc (x * y * c * y)]
      _ = x * x * y * x * y * (c * y) * c := by group
      _ = x * x * y * x * y * (y * c) * c := by rw [hc y]
      _ = x * x * (y * x) * y * y * c * c := by group
      _ = x * x * (x * y * c) * y * y * c * c := by rw [hyx]
      _ = x * x * x * y * (c * (y * y)) * c * c := by group
      _ = x * x * x * y * ((y * y) * c) * c * c := by rw [hc (y * y)]
      _ = x ^ 3 * y ^ 3 * c ^ 3 := by rw [pow_three, pow_three, pow_three]; group
  have fin : ∀ w : FreeGroup (Fin 2), (∀ g, φ w * g = g * φ w) →
      φ b * φ a = φ a * φ b * φ w → ∃ g₃ ∈ N, (a * b) ^ 3 = a ^ 3 * b ^ 3 * w ^ 3 * g₃ := by
    intro w hw hyx
    refine ⟨(a ^ 3 * b ^ 3 * w ^ 3)⁻¹ * (a * b) ^ 3, ?_, (mul_inv_cancel_left _ _).symm⟩
    apply (QuotientGroup.eq_one_iff _).mp
    show φ ((a ^ 3 * b ^ 3 * w ^ 3)⁻¹ * (a * b) ^ 3) = 1
    simp only [map_mul, map_inv, map_pow]
    rw [key _ _ _ hw hyx, inv_mul_cancel]
  constructor
  · apply fin
    · apply hcen
      have h := hmem b⁻¹ a⁻¹
      rwa [commutatorElement_def, inv_inv, inv_inv] at h
    · simp only [map_mul, map_inv]
      group
  · have hw : ∀ g, φ (b * a * b⁻¹ * a⁻¹) * g = g * φ (b * a * b⁻¹ * a⁻¹) := by
      apply hcen
      rw [← commutatorElement_def]
      exact hmem b a
    apply fin _ hw
    calc φ b * φ a = φ (b * a * b⁻¹ * a⁻¹) * (φ a * φ b) := by
          simp only [map_mul, map_inv]
          group
      _ = φ a * φ b * φ (b * a * b⁻¹ * a⁻¹) := hw _
