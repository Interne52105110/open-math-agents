import OMAStatements.S_mo_282761
import Mathlib

/-!
Extract coefficients at multiples of p. Expansion inserts zeros elsewhere, while
the Euler derivative multiplies the nth coefficient by n. Over the prime field
these give complementary parts, and the eigenvalue identities follow by linearity.
-/

open OMA.S_mo_282761 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_282761.main := by
  have uv (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] (f : PowerSeries R) :
      UpOp p (VpOp p f) = f := by
    ext n
    simp [UpOp, VpOp, Nat.mul_div_cancel_left _ hp.out.pos]
  have prod (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] (f g : PowerSeries R) :
      UpOp p (VpOp p g * f) = g * UpOp p f := by
    ext n
    rw [UpOp, coeff_mk, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    let s := (Finset.range (n+1)).image (fun i => p*i)
    have sub : s ⊆ Finset.range (p*n+1) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    rw [← Finset.sum_subset sub]
    · unfold s
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.out.pos h)]
      apply Finset.sum_congr rfl
      intro i _
      simp [VpOp, UpOp, Nat.mul_div_cancel_left _ hp.out.pos, Nat.mul_sub]
    · intro i hi hn
      have nd : ¬ p ∣ i := by
        rintro ⟨j,rfl⟩
        exact hn (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.out.pos)),rfl⟩)
      simp [VpOp, nd]
  have der {R : Type} [CommRing R] (h : PowerSeries R) (n : ℕ) :
      coeff n (X * derivative R h) = coeff n h * n := by
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ]
  have red (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
      PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
        UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
    rw [HeckeTp, map_add, map_mul, map_C, map_pow, map_natCast, CharP.cast_eq_zero,
      zero_pow (show k-1 ≠ 0 by omega), map_zero, zero_mul, add_zero]
    ext n
    rw [coeff_map, UpOp, coeff_mk, UpOp, coeff_mk, coeff_map]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have vp (g : PowerSeries (ZMod p)) : VpOp p g = g ^ p := by
      have h : PowerSeries.map (frobenius (ZMod p) p) (expand p hp.out.ne_zero g) = g ^ p :=
        MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
      rw [← h]
      ext n
      rw [VpOp, coeff_mk, coeff_map, frobenius_def, ZMod.pow_card, coeff_expand]
    have dec (f : PowerSeries (ZMod p)) : ∃ h : PowerSeries (ZMod p),
        f = (UpOp p f) ^ p + X * derivative (ZMod p) h := by
      refine ⟨PowerSeries.mk (fun n => coeff n f / (n : ZMod p)), ?_⟩
      rw [← vp]
      ext n
      rw [map_add, der, coeff_mk, VpOp, coeff_mk]
      by_cases hn : p ∣ n
      · rw [if_pos hn, UpOp, coeff_mk, Nat.mul_div_cancel' hn,
          (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hn, mul_zero, add_zero]
      · rw [if_neg hn, zero_add, div_mul_cancel₀ _ (mt
          (CharP.cast_eq_zero_iff (ZMod p) p n).mp hn)]
    refine ⟨vp, fun f g => by rw [← vp, prod], ?_, dec, ?_⟩
    · intro h
      ext n
      rw [UpOp, coeff_mk, der, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, mul_zero, map_zero]
    · intro Ψ ha hv hd f
      obtain ⟨h,hh⟩ := dec f
      conv_lhs => rw [hh, ha, hv, hd, add_zero]
  · intro p hp
    refine ⟨?_, fun _ _ f g => ⟨prod p f g, uv p g⟩, ?_, red p 2 le_rfl, ?_⟩
    · intro f
      ext n
      rw [coeff_map, UpOp, coeff_mk, UpOp, coeff_mk, coeff_map]
    · intro R _ h
      ext n
      rw [UpOp, coeff_mk, der, coeff_C_mul, der, UpOp, coeff_mk, Nat.cast_mul]
      ring
    · intro he
      have h := congrArg (coeff p) he
      simp only [HeckeTp, map_add, coeff_C_mul, VpOp, coeff_mk, if_pos (dvd_refl p),
        Nat.div_self hp.out.pos, coeff_X, if_true, mul_one, add_eq_left] at h
      exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) h
  · intro p hp k hk
    refine ⟨red p k hk, ?_, ?_⟩
    · intro R _ a f he
      have add (x y : PowerSeries R) : UpOp p (x+y) = UpOp p x + UpOp p y := by
        ext n
        simp only [UpOp, coeff_mk, map_add]
      have cm (b : R) (x : PowerSeries R) : UpOp p (C b * x) = C b * UpOp p x := by
        ext n
        simp only [UpOp, coeff_mk, coeff_C_mul]
      unfold HeckeTp at he
      have hh := congrArg (UpOp p) he
      rw [add, cm, uv, cm] at hh
      refine ⟨by linear_combination hh, ?_, ?_⟩
      · rw [uv]
        linear_combination he
      · intro α β hab hm
        have sub (x y : PowerSeries R) : UpOp p (x-y) = UpOp p x - UpOp p y := by
          ext n
          simp only [UpOp, coeff_mk, map_sub]
        rw [sub, cm, uv]
        rw [← hab, ← hm, map_add, map_mul] at he
        linear_combination he
    · intro a f he
      rw [← red p k hk, he, map_mul, map_C]
      rfl
