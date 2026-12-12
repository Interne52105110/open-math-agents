import OMAStatements.S_mo_454805
import Mathlib

/-!
Invariance: reindex the sum by `g ↦ g * h` using `ρ (g * h) = ρ g ∘ ρ h`. Hermitian: conjugate
symmetry of the inner product, termwise. Positivity: `B u u` is the sum of `‖ρ g u‖ ^ 2`, whose
`g = 1` term is `‖u‖ ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    unfold OMA.S_mo_454805.averagedForm
    calc ∑ g : G, inner ℂ (ρ g (ρ h u)) (ρ g (ρ h v))
        = ∑ g : G, (fun g => inner ℂ (ρ g u) (ρ g v)) (g * h) :=
          Finset.sum_congr rfl (fun g _ => by simp only [map_mul, Module.End.mul_apply])
      _ = ∑ g : G, inner ℂ (ρ g u) (ρ g v) :=
          Equiv.sum_comp (Equiv.mulRight h) (fun g => inner ℂ (ρ g u) (ρ g v))
  · intro u v
    unfold OMA.S_mo_454805.averagedForm
    rw [star_sum]
    exact Finset.sum_congr rfl (fun g _ => inner_conj_symm _ _)
  · intro u
    have hre : (OMA.S_mo_454805.averagedForm ρ u u).re = ∑ g : G, ‖ρ g u‖ ^ 2 := by
      unfold OMA.S_mo_454805.averagedForm
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun g _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)
    have him : (OMA.S_mo_454805.averagedForm ρ u u).im = 0 := by
      unfold OMA.S_mo_454805.averagedForm
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero (fun g _ => inner_self_im (𝕜 := ℂ) _)
    refine ⟨by rw [hre]; positivity, him, ?_⟩
    rw [hre]
    constructor
    · intro h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg ‖ρ g u‖)).1 h0 1
        (Finset.mem_univ _)
      rw [map_one, Module.End.one_apply] at h1
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    · rintro rfl
      simp
