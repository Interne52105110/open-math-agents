import OMAStatements.S_mo_369492
import Mathlib

/-!
Brute-force evaluation of the Killing form on 3x3 coordinate matrices gives
killing X Y = 8 (a c + b d) for symmetric traceless X, Y, hence killing H H = 8.
The radial identity follows from the unconditional chain rule `deriv_comp_mul_left`,
and the eigenvalue identities are ring computations using I^2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369492.main := by
  have h1 : ∀ a b c d : ℝ,
      OMA.S_mo_369492.killing !![a,b;b,-a] !![c,d;d,-c] =
        2 * OMA.S_mo_369492.hyperbolicAtI (OMA.S_mo_369492.orbitTangent !![a,b;b,-a])
          (OMA.S_mo_369492.orbitTangent !![c,d;d,-c]) := by
    intro a b c d
    simp [OMA.S_mo_369492.killing, OMA.S_mo_369492.adMatrix, OMA.S_mo_369492.slBasis,
      OMA.S_mo_369492.hyperbolicAtI, OMA.S_mo_369492.orbitTangent, Matrix.trace_fin_three,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hK : OMA.S_mo_369492.killing OMA.S_mo_369492.H OMA.S_mo_369492.H = 8 := by
    simp [OMA.S_mo_369492.killing, OMA.S_mo_369492.adMatrix, OMA.S_mo_369492.slBasis,
      OMA.S_mo_369492.H, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two]
    norm_num
  have hd : ∀ g : ℝ → ℂ, deriv (fun x => g (2*x)) = fun x => (2:ℂ) * deriv g (2*x) := by
    intro g
    funext x
    rw [deriv_comp_mul_left, Complex.real_smul, Complex.ofReal_ofNat]
  refine ⟨h1, hK, ?_, ?_, ?_⟩
  · intro f t
    simp only [OMA.S_mo_369492.killRadial, OMA.S_mo_369492.hypRadial, hd f,
      deriv_const_mul_field', hd (deriv f), hK, Complex.ofReal_ofNat]
    ring
  · intro l
    rw [OMA.S_mo_369492.killEigen, hK]
    constructor <;> ring
  · intro t
    rw [OMA.S_mo_369492.killEigen, hK]
    push_cast
    linear_combination ((t:ℂ)/2)^2 * Complex.I_sq
