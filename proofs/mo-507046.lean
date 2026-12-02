import OMAStatements.S_mo_507046
import Mathlib

/-!
Take u(x) = b |x|^2 and v(x) = (b - a) + a |x|^2. Both are smooth and nonnegative, they agree on
the unit sphere, and along each coordinate line they are quadratic polynomials, so the operator
with coefficient b applied to v and the operator with coefficient a applied to u both equal
-2 n a b. At the origin u = 0 < b - a = v, so comparison fails.
-/

private lemma mo_507046_sum {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ j, (Function.update x i (x i + t)) j ^ 2 = (∑ j, x j ^ 2) + 2 * x i * t + t ^ 2 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j => (Function.update x i (x i + t)) j ^ 2) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => x j ^ 2) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (Function.update x i (x i + t)) j ^ 2
      = ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  linear_combination h2 + h3 - h1

private lemma mo_507046_d2 (c0 c1 c2 : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c0 + c1 * t + c2 * (t * t)) 0 = 2 * c2 := by
  have h1 : deriv (fun t : ℝ => c0 + c1 * t + c2 * (t * t)) = fun t => c1 + 2 * c2 * t := by
    funext t
    have h : HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * (t * t))
        (0 + c1 * 1 + c2 * (1 * t + t * 1)) t :=
      ((hasDerivAt_const t c0).add ((hasDerivAt_id' t).const_mul c1)).add
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul c2)
    rw [h.deriv]
    ring
  have h2 : deriv (fun t : ℝ => c1 + 2 * c2 * t) = fun _ => 2 * c2 := by
    funext t
    have h : HasDerivAt (fun t : ℝ => c1 + 2 * c2 * t) (0 + 2 * c2 * 1) t :=
      (hasDerivAt_const t c1).add ((hasDerivAt_id' t).const_mul (2 * c2))
    rw [h.deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

private lemma mo_507046_op {n : ℕ} (c d e : ℝ) (x : Fin n → ℝ) :
    OMA.S_mo_507046.ellipticOp c (fun y : Fin n → ℝ => d + e * ∑ j, y j ^ 2) x
      = -c * ((n : ℝ) * (2 * e)) := by
  have h : ∀ i : Fin n, iteratedDeriv 2
      (fun t : ℝ => d + e * ∑ j, (Function.update x i (x i + t)) j ^ 2) 0 = 2 * e := by
    intro i
    have hf : (fun t : ℝ => d + e * ∑ j, (Function.update x i (x i + t)) j ^ 2) =
        fun t : ℝ => (d + e * ∑ j, x j ^ 2) + (2 * e * x i) * t + e * (t * t) := by
      funext t
      have hs := mo_507046_sum x i t
      linear_combination e * hs
    rw [hf]
    exact mo_507046_d2 _ _ _
  show -c * ∑ i : Fin n, iteratedDeriv 2
      (fun t : ℝ => d + e * ∑ j, (Function.update x i (x i + t)) j ^ 2) 0
      = -c * ((n : ℝ) * (2 * e))
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n _ a b ha hab
  have hsq : ∀ x : Fin n → ℝ, 0 ≤ ∑ j, x j ^ 2 := fun x =>
    Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hsm : ∀ m : WithTop ℕ∞, ContDiff ℝ m (fun y : Fin n → ℝ => ∑ j, y j ^ 2) := fun _ =>
    ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  refine ⟨fun y => 0 + b * ∑ j, y j ^ 2, fun y => (b - a) + a * ∑ j, y j ^ 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (hsm _))
  · exact contDiff_const.add (contDiff_const.mul (hsm _))
  · intro x _
    have h1 := mul_nonneg (le_of_lt (lt_trans ha hab)) (hsq x)
    have h2 := mul_nonneg (le_of_lt ha) (hsq x)
    constructor
    · show 0 ≤ 0 + b * ∑ j, x j ^ 2
      linarith
    · show 0 ≤ (b - a) + a * ∑ j, x j ^ 2
      linarith
  · intro x hx
    have hx' : ∑ j, x j ^ 2 = 1 := hx
    show (b - a) + a * ∑ j, x j ^ 2 ≤ 0 + b * ∑ j, x j ^ 2
    rw [hx']
    linarith
  · intro x _
    rw [mo_507046_op, mo_507046_op]
    exact le_of_eq (by ring)
  · have h0 : ∑ j : Fin n, ((0 : Fin n → ℝ) j) ^ 2 = 0 := by simp
    refine ⟨0, ?_, ?_⟩
    · show ∑ j : Fin n, ((0 : Fin n → ℝ) j) ^ 2 < 1
      rw [h0]
      exact zero_lt_one
    · show 0 + b * ∑ j : Fin n, ((0 : Fin n → ℝ) j) ^ 2
        < (b - a) + a * ∑ j : Fin n, ((0 : Fin n → ℝ) j) ^ 2
      rw [h0]
      linarith
