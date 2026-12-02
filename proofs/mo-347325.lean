import OMAStatements.S_mo_347325
import Mathlib

/-!
A supremum in the extended nonnegative reals is zero exactly when every term is zero. If some
E g is nonzero, scaling g by the square root of a natural number k multiplies E g by k, so the
supremum is infinite. For the example take r the swap kernel and s the identity kernel on two
points: both have total weight 1, the energy of s vanishes identically, and the energy of r is
homogeneous of degree two and equals 1 at the function with values 1 and 0.
-/

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_347325.main := by
  have gen : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : V → ℝ≥0∞),
      (∀ (c : ℝ) (g : V), E (c • g) = ENNReal.ofReal (c ^ 2) * E g) →
      ((⨆ g, E g) = 0 ↔ ∀ g, E g = 0) ∧ ((⨆ g, E g) = ∞ ↔ ∃ g, E g ≠ 0) := by
    intro V _ _ E hE
    refine ⟨ENNReal.iSup_eq_zero, fun h => ?_, fun hex => ?_⟩
    · by_contra hcon
      have hall : ∀ g, E g = 0 := fun g => by_contra fun hg => hcon ⟨g, hg⟩
      rw [ENNReal.iSup_eq_zero.mpr hall] at h
      exact ENNReal.zero_ne_top h
    · obtain ⟨g, hg⟩ := hex
      by_contra hne
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hg hne
      have h1 : E (Real.sqrt k • g) = (k : ℝ≥0∞) * E g := by
        rw [hE, Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)), ENNReal.ofReal_natCast]
      have h2 : E (Real.sqrt k • g) ≤ ⨆ g, E g := le_iSup E _
      rw [h1] at h2
      exact absurd hk (not_lt.mpr h2)
  have hen : ∀ (r : Fin 2 → Fin 2 → ℝ) (c : ℝ) (g : Fin 2 → ℝ),
      OMA.S_mo_347325.energy r (c • g) = c ^ 2 * OMA.S_mo_347325.energy r g := by
    intro r c g
    unfold OMA.S_mo_347325.energy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ : ∃ r : Fin 2 → Fin 2 → ℝ, r = fun x y => if x = y then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 2 → Fin 2 → ℝ, s = fun x y => if x = y then 1 else 0 := ⟨_, rfl⟩
  refine ⟨gen, r, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]
    refine ⟨fun x y => ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · by_cases h : x = y <;> simp [h]
    · rw [Fin.sum_univ_two]
      simp
    · rw [Fin.sum_univ_two]
      simp
  · rw [hs]
    refine ⟨fun x y => ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · by_cases h : x = y <;> simp [h]
    · rw [Fin.sum_univ_two]
      simp
    · rw [Fin.sum_univ_two]
      simp
  · rw [hr]
    unfold OMA.S_mo_347325.total OMA.S_mo_347325.weight
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  · rw [hs]
    unfold OMA.S_mo_347325.total OMA.S_mo_347325.weight
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  · have h1 : OMA.S_mo_347325.energy r ![1, 0] = 1 := by
      rw [hr]
      unfold OMA.S_mo_347325.energy OMA.S_mo_347325.weight
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    refine (gen (Fin 2 → ℝ) (fun g => ENNReal.ofReal (OMA.S_mo_347325.energy r g))
      (fun c g => ?_)).2.mpr ⟨![1, 0], ?_⟩
    · show ENNReal.ofReal (OMA.S_mo_347325.energy r (c • g))
        = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (OMA.S_mo_347325.energy r g)
      rw [hen r c g, ENNReal.ofReal_mul (sq_nonneg c)]
    · show ENNReal.ofReal (OMA.S_mo_347325.energy r ![1, 0]) ≠ 0
      rw [h1, ENNReal.ofReal_one]
      exact one_ne_zero
  · have h0 : ∀ g : Fin 2 → ℝ, OMA.S_mo_347325.energy s g = 0 := by
      intro g
      rw [hs]
      unfold OMA.S_mo_347325.energy OMA.S_mo_347325.weight
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    refine ENNReal.iSup_eq_zero.mpr fun g => ?_
    show ENNReal.ofReal (OMA.S_mo_347325.energy s g) = 0
    rw [h0 g, ENNReal.ofReal_zero]
