import OMAStatements.S_mo_444600
import Mathlib

/-!
Integrate the derivative of the product of the first derivative with
the test function. The boundary conditions give the two endpoint terms.
Symmetry then gives orthogonality for distinct eigenvalues.
-/

open OMA.S_mo_444600 in
theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b l r q hq
  have symm (u v : ℝ → ℝ) : robinForm a b l r q u v = robinForm a b l r q v u := by
    unfold robinForm
    have e : (fun x => deriv u x * deriv v x + q x * u x * v x) =
        (fun x => deriv v x * deriv u x + q x * v x * u x) := by funext x; ring
    rw [e]
    ring
  have green (u v : ℝ → ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v)
      (bc : RobinBC a b l r u) :
      (∫ x in a..b, schrodingerOp q u x * v x) = robinForm a b l r q u v := by
    obtain ⟨_, hd, h₀, h₁, h₂⟩ := hu
    obtain ⟨hv', _, hv₀, hv₁, _⟩ := hv
    have eq : (fun x => deriv u x * deriv v x + q x * u x * v x) =
        (fun x => schrodingerOp q u x * v x + (deriv (deriv u) x * v x +
          deriv u x * deriv v x)) := by
      funext x
      unfold schrodingerOp
      ring
    have hi : IntervalIntegrable (fun x => deriv (deriv u) x * v x + deriv u x * deriv v x)
        MeasureTheory.volume a b := ((h₂.mul hv₀).add (h₁.mul hv₁)).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hj : IntervalIntegrable (fun x => schrodingerOp q u x * v x)
        MeasureTheory.volume a b := ((h₂.neg.add (hq.mul h₀)).mul hv₀).intervalIntegrable
      (μ := MeasureTheory.volume)
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hd x hx).hasDerivAt.mul (hv' x hx).hasDerivAt) hi
    simp only [Pi.mul_apply] at ft
    unfold robinForm
    rw [eq, intervalIntegral.integral_add hj hi, ft]
    rw [bc.1, neg_eq_iff_eq_neg.mp bc.2]
    ring
  have eig (u v : ℝ → ℝ) (t : ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v)
      (bc : RobinBC a b l r u) (he : ∀ x ∈ Set.uIcc a b, schrodingerOp q u x = t * u x) :
      robinForm a b l r q u v = t * ∫ x in a..b, u x * v x := by
    rw [← green u v hu hv bc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp
    rw [he x hx, mul_assoc]
  refine ⟨symm, green, ?_, ?_⟩
  · intro u t hu bc he hn
    rw [eq_div_iff hn, eig u u t hu hu bc he]
    simp only [pow_two]
  · intro u v t s hu hv bu bv eu ev hne
    have h := symm u v
    rw [eig u v t hu hv bu eu, eig v u s hv hu bv ev,
      show (fun x => v x * u x) = (fun x => u x * v x) from funext fun _ => mul_comm _ _] at h
    exact (mul_eq_zero.mp (show (t - s) * (∫ x in a..b, u x * v x) = 0 by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)
