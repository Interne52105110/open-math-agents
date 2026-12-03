import OMAStatements.S_mo_489897
import Mathlib

/-!
Each chart is an integral domain, so every graph is saturated, and the two graphs meet in zero
since the section coefficient is nonzero. On the chart of X₁ the section coefficient is the
variable X₀: X₀ • (0, 1) = (-1, 0) + (1, X₀) lies in the sum, but (0, 1) would force
1 = X₀ * b, impossible after taking constant coefficients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  have hsat : ∀ (i : Fin 3) (s : OMA.S_mo_489897.Chart i),
      OMA.S_mo_489897.Saturated (OMA.S_mo_489897.graph s) := by
    intro i s c hc v hv
    change c * v.2 = s * (c * v.1) at hv
    change v.2 = s * v.1
    have h : c * (v.2 - s * v.1) = 0 := by rw [mul_sub, hv]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)
  have hne : ∀ i : Fin 3, OMA.S_mo_489897.sectionCoeff i ≠ 0 := by
    intro i
    unfold OMA.S_mo_489897.sectionCoeff
    split_ifs
    · exact one_ne_zero
    · exact MvPolynomial.X_ne_zero _
  have hs1 : OMA.S_mo_489897.sectionCoeff 1 =
      MvPolynomial.X (⟨0, by decide⟩ : {j : Fin 3 // j ≠ 1}) := by
    unfold OMA.S_mo_489897.sectionCoeff
    rw [dif_neg (by decide)]
  refine ⟨fun i => ⟨hsat i _, hsat i _, ?_⟩, ?_⟩
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨h1, h2⟩ := hv
    change v.2 = 0 * v.1 at h1
    change v.2 = OMA.S_mo_489897.sectionCoeff i * v.1 at h2
    rw [zero_mul] at h1
    rw [h1] at h2
    rw [Submodule.mem_bot]
    exact Prod.ext ((mul_eq_zero.mp h2.symm).resolve_left (hne i)) h1
  · intro hS
    have key := hS (MvPolynomial.X (⟨0, by decide⟩ : {j : Fin 3 // j ≠ 1}))
      (MvPolynomial.X_ne_zero _) ((0, 1) : OMA.S_mo_489897.Chart 1 × OMA.S_mo_489897.Chart 1) (by
        rw [Submodule.mem_sup]
        refine ⟨(-1, 0), ?_, (1, MvPolynomial.X ⟨0, by decide⟩), ?_, ?_⟩
        · change (0 : OMA.S_mo_489897.Chart 1) = 0 * -1
          rw [zero_mul]
        · change MvPolynomial.X _ = OMA.S_mo_489897.sectionCoeff 1 * 1
          rw [hs1, mul_one]
        · exact Prod.ext (by simp) (by simp))
    rw [Submodule.mem_sup] at key
    obtain ⟨y, hy, z, hz, hyz⟩ := key
    have h2 := congrArg Prod.snd hyz
    rw [Prod.snd_add] at h2
    change y.2 + z.2 = 1 at h2
    change y.2 = 0 * y.1 at hy
    change z.2 = OMA.S_mo_489897.sectionCoeff 1 * z.1 at hz
    rw [hy, hz, hs1, zero_mul, zero_add] at h2
    have h3 := congrArg MvPolynomial.constantCoeff h2
    rw [map_mul, MvPolynomial.constantCoeff_X, zero_mul, map_one] at h3
    exact zero_ne_one h3
