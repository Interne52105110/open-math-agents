import OMAStatements.S_mo_94884
import Mathlib

/-!
Take a smooth bump function `φ` with `φ x = 1` whose support lies in the complement of `U`, and put
`g = f + φ * (z - f x)`. It is continuously differentiable, it agrees with `f` on `U` because `φ`
vanishes there, and `g x = f x + (z - f x) = z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨φ, hφs, -, hφc, -, hφx⟩ := exists_contDiff_tsupport_subset (n := 1) hU
  have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast hφc
  have h1 : ContDiff ℝ 1 (fun y => ((φ y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ1
  refine ⟨fun y => f y + ((φ y : ℝ) : ℂ) * (z - f x), hf.add (h1.mul contDiff_const), ?_, ?_⟩
  · intro y hy
    have h0 : φ y = 0 := by
      by_contra hne
      exact hφs (subset_tsupport φ hne) hy
    show f y + ((φ y : ℝ) : ℂ) * (z - f x) = f y
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
  · show f x + ((φ x : ℝ) : ℂ) * (z - f x) = z
    rw [hφx, Complex.ofReal_one, one_mul]
    ring
