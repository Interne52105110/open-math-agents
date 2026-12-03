import OMAStatements.S_mo_258751
import Mathlib

/-!
The statement is false. Let `c = A * A = -1`. The map `ψ` sending every `a k` to `1` and every
`xa k` to `c` is a homomorphism `Q_8 → SU(2)`. If `ψ = φ ∘ ι`, then `φ A = 1` and `φ X = c`.
But `X` and `A` are conjugate in `SU(2)` (`X * G = G * A` for an explicit `G`), so `φ X = 1`,
contradicting `c ≠ 1`.
-/

open OMA.S_mo_258751 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro h
  have hAA : ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hcc : (A * A) * (A * A) = (1 : SU2) := by
    apply Subtype.ext
    show ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [hAA]
    simp
  have hc1 : A * A ≠ (1 : SU2) := by
    intro hc
    have := congrArg (fun m : SU2 => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hc
    rw [hAA] at this
    norm_num at this
  have hg : !![(1 + Complex.I) / 2, (1 + Complex.I) / 2; -(1 - Complex.I) / 2, (1 - Complex.I) / 2]
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff,
          Complex.conj_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> norm_num
    · simp [Matrix.det_fin_two, Complex.ext_iff]
      norm_num
  let G : SU2 := ⟨_, hg⟩
  have key : (X : Matrix (Fin 2) (Fin 2) ℂ) *
      !![(1 + Complex.I) / 2, (1 + Complex.I) / 2; -(1 - Complex.I) / 2, (1 - Complex.I) / 2] =
      !![(1 + Complex.I) / 2, (1 + Complex.I) / 2; -(1 - Complex.I) / 2, (1 - Complex.I) / 2] *
      (A : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, A, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      <;> norm_num
  have hXG : X * G = G * A := Subtype.ext key
  let f : QuaternionGroup 2 → SU2 := fun g => match g with
    | .a _ => 1
    | .xa _ => A * A
  have hf : ∀ x y : QuaternionGroup 2, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · rw [QuaternionGroup.a_mul_a]
      exact (one_mul 1).symm
    · rw [QuaternionGroup.a_mul_xa]
      exact (one_mul (A * A)).symm
    · rw [QuaternionGroup.xa_mul_a]
      exact (mul_one (A * A)).symm
    · rw [QuaternionGroup.xa_mul_xa]
      exact hcc.symm
  obtain ⟨φ, -, hφ⟩ := h (MonoidHom.mk' f hf)
  have hiA : iota (QuaternionGroup.a 1) = A := by
    show A ^ (1 : ZMod (2 * 2)).val = A
    rw [show (1 : ZMod (2 * 2)).val = 1 from rfl, pow_one]
  have hiX : iota (QuaternionGroup.xa 0) = X := by
    show X * A ^ (0 : ZMod (2 * 2)).val = X
    rw [show (0 : ZMod (2 * 2)).val = 0 from rfl, pow_zero, mul_one]
  have hA : φ A = 1 := by
    have := hφ (QuaternionGroup.a 1)
    rw [hiA] at this
    exact this.symm
  have hX : φ X = A * A := by
    have := hφ (QuaternionGroup.xa 0)
    rw [hiX] at this
    exact this.symm
  have h2 := congrArg φ hXG
  rw [map_mul, map_mul, hA, mul_one, mul_eq_right, hX] at h2
  exact hc1 h2
