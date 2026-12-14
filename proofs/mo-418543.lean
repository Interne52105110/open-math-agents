import OMAStatements.S_mo_418543
import Mathlib

/-!
Normalize directions by their cost. The dual supremum then gives a lower
bound on the cost of crossing a half-space, and every larger budget permits
a strict crossing. On the normal line the unreversed distance has two slopes.
-/

open OMA.S_mo_418543 in
theorem OMA.solution : type_of% @OMA.S_mo_418543.main := by
  intro N φ ν hn hp hom hc
  obtain ⟨c, hc, bound⟩ := hc
  have hz : φ 0 = 0 := by simpa using hom 0 0 le_rfl
  have ds (u v : Fin N → ℝ) (t : ℝ) : dot u (t • v) = t * dot u v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have dn (v : Fin N → ℝ) : dot (-ν) v = -dot ν v := by
    simp [dot, Finset.sum_neg_distrib]
  have da (x y : Fin N → ℝ) : dot ν (x + y) = dot ν x + dot ν y := by
    simp [dot, mul_add, Finset.sum_add_distrib]
  have db (x y : Fin N → ℝ) : dot ν (x - y) = dot ν x - dot ν y := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  have pos (u : Fin N → ℝ) (hu : u ≠ 0) : 0 < dot u u := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  let A (u : Fin N → ℝ) := {r : ℝ | ∃ v, φ v = 1 ∧ r = dot u v}
  have bd (u : Fin N → ℝ) : BddAbove (A u) := by
    refine ⟨∑ i, |u i| * (1 / c), ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    have hv' : ‖v‖ ≤ 1 / c := (le_div_iff₀' hc).mpr ((bound v).trans_eq hv)
    have hi := (norm_le_pi_norm v i).trans hv'
    rw [Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _)))
  have unit (v : Fin N → ℝ) (hv : v ≠ 0) : φ ((φ v)⁻¹ • v) = 1 := by
    rw [hom _ _ (inv_nonneg.mpr (hp v hv).le), inv_mul_cancel₀ (hp v hv).ne']
  have dual (u : Fin N → ℝ) (hu : u ≠ 0) : 0 < dualNorm φ u := by
    have h : dot u ((φ u)⁻¹ • u) ∈ A u := ⟨_, unit u hu, rfl⟩
    apply lt_of_lt_of_le _ (le_csSup (bd u) h)
    rw [ds]
    exact mul_pos (inv_pos.mpr (hp u hu)) (pos u hu)
  have cost (u : Fin N → ℝ) (hu : u ≠ 0) (a : ℝ) (S : Set ℝ)
      (lo : ∀ r ∈ S, ∃ v, r = φ v ∧ a ≤ dot u v)
      (up : ∀ v, a < dot u v → φ v ∈ S) :
      sInf S = max a 0 / dualNorm φ u := by
    have hd := dual u hu
    have approx (b : ℝ) (hb : max a 0 / dualNorm φ u < b) : ∃ r ∈ S, r < b := by
      obtain ⟨t, ht, htb⟩ := exists_between hb
      have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hd.le) ht
      have hat : a / t < sSup (A u) :=
        (div_lt_iff₀' ht0).mpr ((le_max_left _ _).trans_lt ((div_lt_iff₀ hd).mp ht))
      obtain ⟨_, ⟨v,hv,rfl⟩, h⟩ := exists_lt_of_lt_csSup
        (show (A u).Nonempty from ⟨_, _, unit u hu, rfl⟩) hat
      refine ⟨_, up (t • v) ?_, ?_⟩
      · rw [ds]
        exact (div_lt_iff₀' ht0).mp h
      · rwa [hom t v ht0.le, hv, mul_one]
    obtain ⟨r, hr, _⟩ := approx _ (lt_add_one _)
    refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨r, hr⟩
    · intro z hz'
      obtain ⟨v,rfl,hv⟩ := lo z hz'
      rw [div_le_iff₀ hd]
      by_cases h : v = 0
      · subst v
        simp [dot] at hv
        rw [hz, zero_mul, max_eq_right hv]
      have hsup : dot u ((φ v)⁻¹ • v) ≤ dualNorm φ u :=
        le_csSup (bd u) ⟨_, unit v h, rfl⟩
      rw [ds, ← div_eq_inv_mul] at hsup
      exact max_le (hv.trans ((div_le_iff₀' (hp v h)).mp hsup))
        (mul_pos (hp v h) hd).le
    · intro b hb
      by_contra! h
      obtain ⟨z,hz',hlt⟩ := approx b h
      exact hlt.not_ge (hb hz')
  have hm := neg_ne_zero.mpr hn
  have inside (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, dot ν y ≤ 0 ∧ r = φ (y - x)} =
        max (dot ν x) 0 / dualNorm φ (-ν) := by
    apply cost _ hm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_, rfl, by rw [dn, db]; linarith⟩
    · intro v hv
      rw [dn] at hv
      exact ⟨v + x, by rw [da]; linarith, by rw [add_sub_cancel_right]⟩
  have outside (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, ¬ dot ν y ≤ 0 ∧ r = φ (x - y)} =
        max (-dot ν x) 0 / dualNorm φ (-ν) := by
    apply cost _ hm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_, rfl, by rw [dn, db]; linarith⟩
    · intro v hv
      rw [dn] at hv
      exact ⟨x - v, by rw [db]; linarith, by rw [sub_sub_cancel]⟩
  have other (x : Fin N → ℝ) :
      sInf {r : ℝ | ∃ y, ¬ dot ν y ≤ 0 ∧ r = φ (y - x)} =
        max (-dot ν x) 0 / dualNorm φ ν := by
    apply cost _ hn
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_, rfl, by rw [db]; linarith⟩
    · intro v hv
      exact ⟨v + x, by rw [da]; linarith, by rw [add_sub_cancel_right]⟩
  have formula (x : Fin N → ℝ) : signedDist φ ν x = dot ν x / dualNorm φ (-ν) := by
    unfold OMA.S_mo_418543.signedDist
    rw [inside, outside, ← sub_div]
    rcases le_total 0 (dot ν x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  refine ⟨dual _ hm, formula, ?_, ?_⟩
  · intro x
    rw [funext formula]
    unfold dot
    fun_prop
  · intro hne hd
    let f := fun t : ℝ => unreversedSignedDist φ ν (t • ν)
    have hf : DifferentiableAt ℝ f 0 := by
      have h : DifferentiableAt ℝ (fun t : ℝ => t • ν) 0 := by fun_prop
      exact DifferentiableAt.comp 0 (show DifferentiableAt ℝ (unreversedSignedDist φ ν)
        ((0 : ℝ) • ν) by simpa using hd) h
    have h0 := pos ν hn
    have slope (d : ℝ) : HasDerivAt (fun t : ℝ => t * dot ν ν / d) (dot ν ν / d) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (dot ν ν)).div_const d
    have right : HasDerivWithinAt f (dot ν ν / dualNorm φ (-ν)) (Set.Ici 0) 0 := by
      apply (slope _).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro t ht
      have h := mul_nonneg (show 0 ≤ t from ht) h0.le
      unfold f unreversedSignedDist
      rw [inside, other, ds, max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_div, sub_zero]
    have left : HasDerivWithinAt f (dot ν ν / dualNorm φ ν) (Set.Iic 0) 0 := by
      apply (slope _).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      intro t ht
      have h := mul_nonpos_of_nonpos_of_nonneg (show t ≤ 0 from ht) h0.le
      unfold f unreversedSignedDist
      rw [inside, other, ds, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_div,
        zero_sub, neg_div, neg_neg]
    have eq := (right.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      ((hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).trans
        ((hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
          (left.derivWithin (uniqueDiffWithinAt_Iic _))))
    exact hne (mul_left_cancel₀ h0.ne'
      ((div_eq_div_iff (dual _ hm).ne' (dual _ hn).ne').mp eq).symm)
