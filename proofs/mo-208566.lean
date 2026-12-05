import OMAStatements.S_mo_208566
import Mathlib

/-!
The statement is false as formalised. In `frobeniusGenerator` the argument
`Multiplicative.ofAdd 1` is elaborated against the type of `GrpCat.of (Multiplicative ℤ)`,
so its `1` is the unit of `Multiplicative ℤ` and not the integer one: the
"generator" is the identity of the profinite integers. Then the second part fails for
the trivial map π = 1 on Gal(ℂ/ℝ), with U = ⊥ and g complex conjugation: its kernel is
everything, which is the fixing subgroup of ⊥, and π g = 1 is the generator; but
⊥ ⊔ fixedField(closure ⟨conj⟩) is not ⊤, as conjugation moves i.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208566.main) := by
  intro h
  have hfrob : OMA.S_mo_208566.frobeniusGenerator = 1 := rfl
  have : Algebra.IsQuadraticExtension ℝ ℂ :=
    { finrank_eq_two' := Complex.finrank_real_complex }
  let π : (ℂ ≃ₐ[ℝ] ℂ) →ₜ* OMA.S_mo_208566.profiniteIntegers := 1
  have hπ : π.toMonoidHom.ker = (⊥ : IntermediateField ℝ ℂ).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_bot]
    exact eq_top_iff.mpr fun σ _ => MonoidHom.mem_ker.mpr rfl
  have h2 := h.2 ℝ ℂ ⊥ π Complex.conjAe hπ (by rw [hfrob]; rfl)
  rw [bot_sup_eq] at h2
  have hI : Complex.I ∈ IntermediateField.fixedField
      (Subgroup.zpowers Complex.conjAe).topologicalClosure := by
    rw [h2]
    trivial
  have hc := (IntermediateField.mem_fixedField_iff _ _).mp hI Complex.conjAe
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  rw [Complex.conjAe_coe, Complex.conj_I] at hc
  have him := congrArg Complex.im hc
  norm_num at him
