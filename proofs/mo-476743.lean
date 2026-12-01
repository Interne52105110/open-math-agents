import OMAStatements.S_mo_476743

/-!
* The first claim is a check on the eight entries.
* For `T = assemble e o` the three orthogonality sums are the conjugates of the three components
  of `sliceMap e o`, so `T` is all-orthogonal iff `o` is in the kernel.
* `sliceMap e` goes from a real space of dimension `8` to one of dimension `6`: its kernel has
  dimension at least `2`.
* Let `G u = sliceMap e (u₀, u₁, u₂, 0)`, a real-linear endomorphism of `ℂ³`. If `G u = 0` then
  `‖e₀‖ ‖u₀‖ ≤ ‖e₁‖ ‖u₁‖ + ‖e₂‖ ‖u₂‖` and the two similar inequalities hold; adding them,
  `(‖e₀‖ - ‖e₁‖ - ‖e₂‖ - ‖e₃‖) (‖u₀‖ + ‖u₁‖ + ‖u₂‖) ≤ 0`, so `u = 0`. Hence `G` is injective, so
  bijective, and `G u = - sliceMap e (0, 0, 0, w)` has exactly one solution.
-/

open OMA.S_mo_476743

namespace MO476743

theorem sum1 (e o : Entries 4) :
    (∑ i, ∑ j, assemble e o i j 0 * star (assemble e o i j 1)) = star (sliceMap e o 0) := by
  simp [Fin.sum_univ_two, assemble, sliceMap]
  ring

theorem sum2 (e o : Entries 4) :
    (∑ i, ∑ k, assemble e o i 0 k * star (assemble e o i 1 k)) = star (sliceMap e o 1) := by
  simp [Fin.sum_univ_two, assemble, sliceMap]
  ring

theorem sum3 (e o : Entries 4) :
    (∑ j, ∑ k, assemble e o 0 j k * star (assemble e o 1 j k)) = star (sliceMap e o 2) := by
  simp [Fin.sum_univ_two, assemble, sliceMap]
  ring

theorem part2 (e o : Entries 4) : AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext i
    fin_cases i
    · exact star_eq_zero.mp ((sum1 e o).symm.trans h1)
    · exact star_eq_zero.mp ((sum2 e o).symm.trans h2)
    · exact star_eq_zero.mp ((sum3 e o).symm.trans h3)
  · intro h
    refine ⟨(sum1 e o).trans ?_, (sum2 e o).trans ?_, (sum3 e o).trans ?_⟩
    · rw [h]
      exact star_zero ℂ
    · rw [h]
      exact star_zero ℂ
    · rw [h]
      exact star_zero ℂ

theorem part3 (e : Entries 4) : 2 ≤ Module.finrank ℝ (sliceMap e).ker := by
  have h := (sliceMap e).finrank_range_add_finrank_ker
  have h4 : Module.finrank ℝ (Entries 4) = 8 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have h3 : Module.finrank ℝ (Entries 3) = 6 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hr := Submodule.finrank_le (LinearMap.range (sliceMap e))
  omega

/-- The restriction of `sliceMap e` to the first three odd entries. -/
noncomputable def G (e : Entries 4) : Entries 3 →ₗ[ℝ] Entries 3 where
  toFun u := sliceMap e ![u 0, u 1, u 2, 0]
  map_add' u v := by
    have h : (![(u + v) 0, (u + v) 1, (u + v) 2, 0] : Entries 4)
        = ![u 0, u 1, u 2, 0] + ![v 0, v 1, v 2, 0] := by simp
    rw [h, map_add]
  map_smul' c u := by
    have h : (![(c • u) 0, (c • u) 1, (c • u) 2, 0] : Entries 4) = c • ![u 0, u 1, u 2, 0] := by
      simp
    rw [h, map_smul, RingHom.id_apply]

theorem slice_complete (e : Entries 4) (u : Entries 3) (w : ℂ) :
    sliceMap e (completeOdd u w) = G e u + sliceMap e ![0, 0, 0, w] := by
  have h : completeOdd u w = ![u 0, u 1, u 2, 0] + ![0, 0, 0, w] := by simp [completeOdd]
  rw [h, map_add]
  rfl

theorem norm_bound {x a p q r s t : ℂ} (h : star x * a + p * star r + q * star s + t * 0 = 0) :
    ‖x‖ * ‖a‖ ≤ ‖p‖ * ‖r‖ + ‖q‖ * ‖s‖ := by
  have h1 : star x * a = -(p * star r + q * star s) := by linear_combination h
  calc ‖x‖ * ‖a‖ = ‖star x * a‖ := by rw [norm_mul, norm_star]
    _ = ‖p * star r + q * star s‖ := by rw [h1, norm_neg]
    _ ≤ ‖p * star r‖ + ‖q * star s‖ := norm_add_le _ _
    _ = ‖p‖ * ‖r‖ + ‖q‖ * ‖s‖ := by rw [norm_mul, norm_mul, norm_star, norm_star]

theorem dom {E0 E1 E2 E3 a b c : ℝ} (hE : E1 + E2 + E3 < E0) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hE3 : 0 ≤ E3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h0 : E0 * a ≤ E1 * b + E2 * c)
    (h1 : E0 * b ≤ E1 * a + E3 * c) (h2 : E0 * c ≤ E2 * a + E3 * b) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hS : a + b + c ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    nlinarith [mul_pos (sub_pos.mpr hE) hpos, mul_nonneg hE3 ha, mul_nonneg hE2 hb,
      mul_nonneg hE1 hc]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem G_injective (e : Entries 4) (he : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) :
    Function.Injective (G e) := by
  refine (injective_iff_map_eq_zero (G e)).mpr fun u hu => ?_
  have h0 : star (e 0) * u 0 + e 1 * star (u 1) + e 2 * star (u 2) + star (e 3) * 0 = 0 :=
    congrFun hu 0
  have h1 : star (e 0) * u 1 + e 1 * star (u 0) + e 3 * star (u 2) + star (e 2) * 0 = 0 :=
    congrFun hu 1
  have h2 : star (e 0) * u 2 + e 2 * star (u 0) + e 3 * star (u 1) + star (e 1) * 0 = 0 :=
    congrFun hu 2
  obtain ⟨z0, z1, z2⟩ := dom he (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_bound h0) (norm_bound h1) (norm_bound h2)
  funext i
  fin_cases i
  · exact norm_eq_zero.mp z0
  · exact norm_eq_zero.mp z1
  · exact norm_eq_zero.mp z2

end MO476743

open MO476743 in
theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  refine ⟨?_, part2, part3, ?_⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro e he w
    have hinj : Function.Injective (G e) := G_injective e he
    have hbij : Function.Bijective (G e) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    refine (existsUnique_congr fun u => ?_).mpr
      (hbij.existsUnique (-(sliceMap e ![0, 0, 0, w])))
    rw [part2 e, LinearMap.mem_ker, slice_complete, eq_neg_iff_add_eq_zero]
