import OMAStatements.S_arxiv_2610_36841
import Mathlib

/-!
For B u v = f u * v ^ 2 + g u the nested derivatives are Bs = 2 f v, Bss = 2 f, Bsss = 0,
Brs = 2 f' s, Brss = 2 f'. Substituting, the bracket vanishes identically.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36841.main := by
  intro f g n r s ρ xk xl yk yl _ _ hf _
  have hd1 : ∀ u, deriv (fun v => f u * v ^ 2 + g u) = fun v => 2 * f u * v := fun u =>
    funext fun v => (((hasDerivAt_pow 2 v).const_mul (f u)).add_const (g u)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring) |>.deriv
  have hd2 : ∀ u, deriv (fun v => 2 * f u * v) = fun _ => 2 * f u := fun u =>
    funext fun v => (((hasDerivAt_id v).const_mul (2 * f u)).congr_deriv (mul_one _)).deriv
  have h3 : deriv (fun u => 2 * f u * s) r = 2 * deriv f r * s :=
    ((hf.hasDerivAt.const_mul 2).mul_const s).deriv
  have h4 : deriv (fun u => 2 * f u) r = 2 * deriv f r :=
    (hf.hasDerivAt.const_mul 2).deriv
  simp only [OMA.S_arxiv_2610_36841.antisymmetricCoeff, hd1, hd2, deriv_const', h3, h4]
  ring
