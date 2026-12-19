import OMAStatements.S_mo_153264
import Mathlib

/-!
The normalisation of the twist makes theta(g,1,y), theta(g,x,1) and gamma(1,a,b) equal to 1, and
the cocycle values have norm one, so theta never vanishes. From the DPR relations one gets
D g 1 * D h y = [h = g] D g y, D g x * move y = theta(g,x,y) D g (xy), hence
sector g * move x = D g x and move x * sector (x⁻¹gx) = D g x. These give the bundle axioms; the
transport move x has the right inverse move x⁻¹ * Σ theta(h,x,x⁻¹)⁻¹ D h 1, so it is bijective
in finite dimension. Conversely a bundle gives the DPR relations by moving P h across T x.
For fusion, Fusion at x = 1 is the sector condition, summing over g gives the transport
condition, and conversely H g x = sector g * move x lets one expand with the sector condition,
where only the diagonal terms survive.
-/

open OMA.S_mo_153264 in
theorem OMA.solution : type_of% @OMA.S_mo_153264.main := by
  intro K _ _ _ w A B C _ _ _ _ _ _ _
  have hc1 : ∀ g : K, conjBy g 1 = g := by
    intro g
    unfold conjBy
    group
  have hθ1 : ∀ g y : K, theta w g 1 y = 1 := by
    intro g y
    unfold theta
    rw [(w.norm g y).2.1, (w.norm y _).1, (w.norm _ y).1, mul_one, div_one]
  have hθx1 : ∀ g x : K, theta w g x 1 = 1 := by
    intro g x
    unfold theta
    rw [(w.norm g x).2.2, (w.norm x _).2.1, (w.norm x _).2.2, mul_one, div_one]
  have hγ1 : ∀ a b : K, gamma w 1 a b = 1 := by
    intro a b
    unfold gamma
    rw [(w.norm a b).2.2, (w.norm _ _).1, (w.norm a _).2.1, mul_one, div_one]
  have hwne : ∀ a b c : K, w.w a b c ≠ 0 := by
    intro a b c h
    have h1 := w.unit a b c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hθne : ∀ g x y : K, theta w g x y ≠ 0 := fun g x y =>
    div_ne_zero (mul_ne_zero (hwne _ _ _) (hwne _ _ _)) (hwne _ _ _)
  have hgen : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (D : Act K V), DPR w D →
      (∀ g h y, D g 1 * D h y = if h = g then D g y else 0) ∧
      (∀ g x y, D g x * move D y = theta w g x y • D g (x * y)) ∧
      (∀ g x, sector D g * move D x = D g x) ∧
      (∀ g x, move D x * sector D (conjBy g x) = D g x) := by
    intro V _ _ D hD
    obtain ⟨-, hmul⟩ := hD
    have hm : ∀ g x y, D g x * move D y = theta w g x y • D g (x * y) := by
      intro g x y
      rw [move, Finset.mul_sum, Finset.sum_eq_single (conjBy g x)]
      · rw [hmul, if_pos rfl]
      · intro h _ hne
        rw [hmul, if_neg hne]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    refine ⟨?_, hm, ?_, ?_⟩
    · intro g h y
      rw [hmul, hc1, hθ1, one_smul, one_mul]
    · intro g x
      show D g 1 * move D x = D g x
      rw [hm, hθ1, one_smul, one_mul]
    · intro g x
      show move D x * D (conjBy g x) 1 = D g x
      rw [move, Finset.sum_mul, Finset.sum_eq_single g]
      · rw [hmul, if_pos rfl, hθx1, one_smul, mul_one]
      · intro h _ hne
        rw [hmul, if_neg]
        intro heq
        unfold conjBy at heq
        exact hne (mul_left_cancel (mul_right_cancel heq)).symm
      · intro hn
        exact absurd (Finset.mem_univ _) hn
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨hF1, hm, he, hf⟩ := hgen A D hD
    obtain ⟨hsum, -⟩ := hD
    constructor
    · unfold Bundle
      refine ⟨hsum, ?_, hsum, ?_, ?_, ?_⟩
      · intro g h
        exact hF1 g h 1
      · intro x
        have hTT : move D x * move D x⁻¹ = ∑ g, theta w g x x⁻¹ • D g 1 := by
          show (∑ g, D g x) * move D x⁻¹ = _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [hm, mul_inv_cancel]
        have hR : move D x * (move D x⁻¹ * ∑ h, (theta w h x x⁻¹)⁻¹ • D h 1) = 1 := by
          rw [← mul_assoc, hTT, Finset.sum_mul, ← hsum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.mul_sum, Finset.sum_eq_single g]
          · rw [smul_mul_assoc, mul_smul_comm, hF1, if_pos rfl, smul_smul,
              mul_inv_cancel₀ (hθne g x x⁻¹), one_smul]
          · intro h _ hne
            rw [smul_mul_assoc, mul_smul_comm, hF1, if_neg hne, smul_zero, smul_zero]
          · intro hn
            exact absurd (Finset.mem_univ _) hn
        have hsurj : Function.Surjective (move D x) := by
          intro v
          exact ⟨(move D x⁻¹ * ∑ h, (theta w h x x⁻¹)⁻¹ • D h 1) v, LinearMap.congr_fun hR v⟩
        exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro g x
        rw [he, hf]
      · intro g x y
        rw [he g x, hm, he g (x * y)]
    · funext g x
      exact he g x
  · intro P T hB
    obtain ⟨hPs, hPP, hT1, -, hcomm, hassoc⟩ := hB
    refine ⟨?_, ?_, ?_⟩
    · unfold DPR
      refine ⟨?_, ?_⟩
      · show ∑ g, P g * T 1 = 1
        rw [hT1, ← Finset.sum_mul, hPs, one_mul]
      · intro g x h y
        show P g * T x * (P h * T y) =
          if h = conjBy g x then theta w g x y • (P g * T (x * y)) else 0
        have hc : T x * P h = P (x * h * x⁻¹) * T x := by
          have h1 := hcomm (x * h * x⁻¹) x
          rw [show conjBy (x * h * x⁻¹) x = h by unfold conjBy; group] at h1
          exact h1.symm
        rw [mul_assoc, ← mul_assoc (T x), hc, ← mul_assoc, ← mul_assoc, hPP]
        by_cases hh : h = conjBy g x
        · have h2 : x * h * x⁻¹ = g := by
            rw [hh]
            unfold conjBy
            group
          rw [if_pos h2, if_pos hh, hassoc]
        · have h2 : x * h * x⁻¹ ≠ g := by
            intro h'
            apply hh
            rw [← h']
            unfold conjBy
            group
          rw [if_neg h2, if_neg hh, zero_mul, zero_mul]
    · funext g
      show P g * T 1 = P g
      rw [hT1, mul_one]
    · funext x
      show ∑ g, P g * T x = T x
      rw [← Finset.sum_mul, hPs, one_mul]
  · intro D E H hD hE hH L
    obtain ⟨hDF1, -, hDe, -⟩ := hgen A D hD
    obtain ⟨hEF1, -, hEe, -⟩ := hgen B E hE
    obtain ⟨-, -, hHe, -⟩ := hgen C H hH
    have hDs : ∀ a x u, sector D a (move D x u) = D a x u := fun a x u =>
      LinearMap.congr_fun (hDe a x) u
    have hEs : ∀ a x v, sector E a (move E x v) = E a x v := fun a x v =>
      LinearMap.congr_fun (hEe a x) v
    have hDsec : ∀ b a x u, sector D b (D a x u) = if a = b then D a x u else 0 := by
      intro b a x u
      refine (LinearMap.congr_fun (hDF1 b a x) u).trans ?_
      split_ifs with hab
      · rw [hab]
      · rfl
    have hEsec : ∀ b a x v, sector E b (E a x v) = if a = b then E a x v else 0 := by
      intro b a x v
      refine (LinearMap.congr_fun (hEF1 b a x) v).trans ?_
      split_ifs with hab
      · rw [hab]
      · rfl
    unfold Fusion Orbifold
    constructor
    · intro hF
      refine ⟨?_, ?_⟩
      · intro g u v
        show H g 1 (L u v) = ∑ a, L (D a 1 u) (E (a⁻¹ * g) 1 v)
        rw [hF]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hγ1, one_smul]
      · intro x u v
        simp only [hDs, hEs]
        show (∑ g, H g x) (L u v) = _
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl (fun g _ => hF g x u v)
    · intro hO g x u v
      obtain ⟨hO1, hO2⟩ := hO
      rw [← hHe g x, Module.End.mul_apply, hO2]
      simp only [hDs, hEs, map_sum, map_smul, hO1]
      refine (Finset.sum_eq_single g ?_ ?_).trans ?_
      · intro g' _ hg'
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [Finset.sum_eq_zero, smul_zero]
        intro b _
        rcases eq_or_ne a b with rfl | hab
        · rw [hEsec, if_neg (fun h => hg' (mul_left_cancel h)), map_zero]
        · rw [hDsec, if_neg hab, map_zero, LinearMap.zero_apply]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_eq_single a]
        · rw [hDsec, if_pos rfl, hEsec, if_pos rfl]
        · intro b _ hb
          rw [hDsec, if_neg (Ne.symm hb), map_zero, LinearMap.zero_apply]
        · intro hn
          exact absurd (Finset.mem_univ _) hn
