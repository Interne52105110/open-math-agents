import OMAStatements.S_mo_201269
import Mathlib

/-!
Factor the character inner product into one-coordinate sums.
Translation by one forces each off-diagonal factor to vanish.
Expand the square and compare the large coefficients to the total.
-/

open OMA.S_mo_201269 ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_201269.main := by
  intro n A c hA hc
  dsimp only
  let e (x : ZMod 3) := omega3 ^ x.val
  have hw : IsPrimitiveRoot omega3 3 := by
    simpa [omega3] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have he (x y : ZMod 3) : e (x + y) = e x * e y := by
    unfold e
    rw [ZMod.val_add, ← pow_add]
    have hm (m : ℕ) : omega3 ^ (m % 3) = omega3 ^ m := by
      rw [hw.eq_orderOf, pow_mod_orderOf]
    exact hm _
  have en (x : ZMod 3) : ‖e x‖ = 1 := by
    simp [e, omega3, norm_pow, Complex.norm_exp]
  have hsum (x y : ZMod 3) :
      ∑ t : ZMod 3, e (t * x) * conj (e (t * y)) = if x = y then 3 else 0 := by
    have hsub (t : ZMod 3) : e (t * x) * conj (e (t * y)) = e (t * (x - y)) := by
      conv_lhs => lhs; rw [show t * x = t * (x - y) + t * y by ring, he]
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, en]
      simp
    simp_rw [hsub]
    split_ifs with h
    · simp [h, e, ZMod.card]
    have hn : e (x - y) ≠ 1 := by
      intro hh
      have hd := (hw.pow_eq_one_iff_dvd (x - y).val).mp hh
      have hz := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt (x - y))
      apply h
      apply sub_eq_zero.mp
      rw [← ZMod.natCast_zmod_val (x - y), hz, Nat.cast_zero]
    have ht := Equiv.sum_comp (Equiv.addLeft (1 : ZMod 3)) (fun t => e (t * (x - y)))
    simp only [Equiv.coe_addLeft, add_mul, one_mul, he, ← Finset.mul_sum] at ht
    exact (mul_eq_zero.mp (show (e (x - y) - 1) * (∑ t, e (t * (x - y))) = 0 by
      rw [sub_mul, ht, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  have orth (x y : Fin n → ZMod 3) :
      ∑ γ, charF3 γ x * conj (charF3 γ y) = if x = y then (3 : ℂ) ^ n else 0 := by
    simp only [charF3, map_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i t => e (t * x i) * conj (e (t * y i)))]
    simp_rw [hsum]
    split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  let α : ℝ := A.card / (3 : ℝ) ^ n
  have ha : 0 < α := by unfold α; positivity
  have parseval : ∑ γ, ‖fHat A γ‖ ^ 2 = α := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    let d := (((3 : ℝ) ^ n : ℝ) : ℂ)⁻¹
    have expand (γ : Fin n → ZMod 3) :
        ((‖fHat A γ‖ ^ 2 : ℝ) : ℂ) =
        d ^ 2 * ∑ x ∈ A, ∑ y ∈ A, charF3 γ x * conj (charF3 γ y) := by
      rw [hsq, fHat, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      unfold d
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    simp_rw [expand]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have row (x : Fin n → ZMod 3) (hx : x ∈ A) :
        ∑ γ, ∑ y ∈ A, charF3 γ x * conj (charF3 γ y) = (3 : ℂ) ^ n := by
      rw [Finset.sum_comm]
      simp_rw [orth]
      simp [hx]
    rw [Finset.sum_congr rfl row, Finset.sum_const, nsmul_eq_mul]
    unfold d α
    push_cast
    field_simp
  refine ⟨parseval, ?_⟩
  let T := Finset.univ.filter (fun γ => c * α ^ 2 ≤ ‖fHat A γ‖)
  have ht : (T.card : ℝ) * (c * α ^ 2) ^ 2 ≤ α := calc
    _ = ∑ _γ ∈ T, (c * α ^ 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ T, ‖fHat A γ‖ ^ 2 := Finset.sum_le_sum fun γ hγ =>
      pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hγ).2 _
    _ ≤ ∑ γ, ‖fHat A γ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = α := parseval
  change (T.card : ℝ) ≤ (c ^ 2 * α ^ 3)⁻¹
  rw [← one_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ha
  linarith
