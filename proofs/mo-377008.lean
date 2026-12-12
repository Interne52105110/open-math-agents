import OMAStatements.S_mo_377008
import Mathlib

/-!
Complete the square in two dimensions. In general integrate the
derivative of the pairing of u and its derivative under PA, and
transpose the second copy of the quadratic form.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  constructor
  · constructor
    · norm_num [Fin.sum_univ_two]
    · intro ξ
      norm_num [Fin.sum_univ_two, Matrix.mul_apply]
      nlinarith [sq_nonneg (9 * ξ 0 + 20 * ξ 1), sq_nonneg (ξ 1)]
  intro N A P c a b u _ hab hp pos du dv cw ha hb
  let M := P * A
  let v := fun i => deriv (u i)
  let w := fun i => deriv (v i)
  let K := fun (f g : Fin N → ℝ → ℝ) (x : ℝ) =>
    ∑ i, ∑ j, M i j * f i x * g j x
  let L := fun x => ∑ i, ∑ j, P i j * u i x * (∑ k, A j k * w k x)
  let S := fun x => ∑ i, ∑ j, (P*A + A.transpose*P) i j * v i x * v j x
  let D := fun x => ∑ i, (v i x)^2
  have l : L = K u w := by
    funext x
    unfold L K M
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have s : S = fun x => 2 * K v v x := by
    funext x
    have tr : A.transpose * P = M.transpose := by
      unfold M
      rw [Matrix.transpose_mul, hp]
    unfold S
    rw [tr]
    simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
    rw [two_mul]
    apply congrArg (K v v x + ·)
    rw [Finset.sum_comm]
    unfold K
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cu (i : Fin N) : Continuous (u i) := (du i).continuous
  have cv (i : Fin N) : Continuous (v i) := (dv i).continuous
  have cw' (i : Fin N) : Continuous (w i) := cw i
  have c1 : Continuous (K v v) := by unfold K; fun_prop
  have c2 : Continuous (K u w) := by unfold K; fun_prop
  have der (x : ℝ) : HasDerivAt (K u v) (K v v x + K u w x) x := by
    unfold K
    simp only [← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (((du i x).hasDerivAt.const_mul (M i j)).mul (dv j x).hasDerivAt)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f' := fun x => K v v x + K u w x) (fun x _ => der x) ((c1.add c2).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable a b) (c2.intervalIntegrable a b),
    show K u v b = 0 by simp [K, hb], show K u v a = 0 by simp [K, ha]] at e
  change 2 * (∫ x in a..b, L x) = -(∫ x in a..b, S x) ∧
    2 * (∫ x in a..b, L x) ≤ -c * (∫ x in a..b, D x)
  have res : 2 * (∫ x in a..b, L x) = -(∫ x in a..b, S x) := by
    rw [l, s, intervalIntegral.integral_const_mul]
    linarith
  refine ⟨res, ?_⟩
  rw [res, neg_mul, neg_le_neg_iff, ← intervalIntegral.integral_const_mul]
  have cs : Continuous S := by rw [s]; exact continuous_const.mul c1
  have cd : Continuous D := by unfold D; fun_prop
  exact intervalIntegral.integral_mono_on hab ((continuous_const.mul cd).intervalIntegrable a b)
    (cs.intervalIntegrable a b) (fun x _ => pos (fun i => v i x))
