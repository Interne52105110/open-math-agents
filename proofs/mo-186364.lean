import OMAStatements.S_mo_186364
import Mathlib

/-!
For the same root 1, use orders 1 and 2 at z = 1/2.
Comparing the equations at h and 2h eliminates the exponentials.
The limiting prefactors would agree, but their squares differ.
-/

open Filter Topology OMA.S_mo_186364 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186364.main) := by
  intro H
  let z : ℂ := 1 / 2
  have hz : ‖z‖ < 1 := by norm_num [z, norm_div]
  obtain ⟨e, he, pe⟩ := H 1 1 z (by decide) (one_pow _) hz
  obtain ⟨f, hf, pf⟩ := H 2 1 z (by decide) (one_pow _) hz
  let a := prefactor 1 1 z
  let b := prefactor 2 1 z
  have half (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    rw [← Complex.cpow_mul_ofNat]
    norm_num
  have negHalf (x : ℂ) : (x ^ (-(1 / 2) : ℂ)) ^ 2 = x⁻¹ := by
    rw [← Complex.cpow_mul_ofNat]
    norm_num [Complex.cpow_neg_one]
  have ha : a ^ 2 = 2 := by
    norm_num [a, prefactor, z, Finset.prod_range_succ, mul_pow, Complex.cpow_neg_one, half]
  have hb : b ^ 2 = 6 := by
    norm_num [b, prefactor, z, Finset.prod_range_succ, mul_pow, Complex.cpow_neg_one, half, negHalf]
  let L := 𝓝[<] (0 : ℝ)
  have ht : Tendsto (fun h : ℝ => h) L (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun h : ℝ => h + h) L L := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ht.add ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact add_neg (show h < 0 from hh) (show h < 0 from hh)
  let A := fun h => a * (1 + e h)
  let B := fun h => b * (1 + f h)
  have ta : Tendsto A L (𝓝 a) := by
    simpa [A] using (he.trans_tendsto ht).const_add (1 : ℂ) |>.const_mul a
  have tb : Tendsto B L (𝓝 b) := by
    simpa [B] using (hf.trans_tendsto ht).const_add (1 : ℂ) |>.const_mul b
  let U := fun n : ℕ => dilog (z ^ n) / (n : ℂ) ^ 2
  let E := fun (n : ℕ) (h : ℝ) => Complex.exp (U n / (h : ℂ))
  have dbl (n : ℕ) (h : ℝ) : E n h = E n (h + h) ^ 2 := by
    unfold E
    rw [sq, ← Complex.exp_add, Complex.ofReal_add, ← two_mul]
    congr 1
    ring
  have eq : ∀ᶠ h in L, E 1 h * A h = E 2 h * B h := by
    filter_upwards [pe, pf] with h p q
    simpa only [leading, mul_assoc] using p.symm.trans q
  have lim : a * b ^ 2 = b * a ^ 2 := by
    apply tendsto_nhds_unique_of_eventuallyEq (ta.mul ((tb.comp hd).pow 2))
      (tb.mul ((ta.comp hd).pow 2))
    filter_upwards [eq, hd.eventually eq] with h p q
    change A h * B (h + h) ^ 2 = B h * A (h + h) ^ 2
    rw [dbl 1 h, dbl 2 h] at p
    apply mul_left_cancel₀ (pow_ne_zero 2 (show E 1 (h + h) ≠ 0 from Complex.exp_ne_zero _))
    have r := congrArg (fun x : ℂ => x ^ 2) q
    rw [mul_pow, mul_pow] at r
    linear_combination B (h + h) ^ 2 * p - B h * r
  rw [ha, hb] at lim
  have r := congrArg (fun x : ℂ => x ^ 2) lim
  rw [mul_pow, mul_pow, ha, hb] at r
  norm_num at r
