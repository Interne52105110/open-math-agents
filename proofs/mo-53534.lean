import OMAStatements.S_mo_53534
import Mathlib

/-!
Take x = 1 and y = s, the transposition. KL 1 s fails: for S = {s}, the span of C s = (v, 1) is
stable under T, since T (r (v,1)) = (r v⁻¹) (v,1), but it does not contain C 1 = (1,0).
Stein 1 s holds: sat s A forces N = 0 (strictness of N and of N twisted by s), so A = 0, and
sat 1 0 holds with g = h = 1, N = 0. Hence the equivalence fails at (1, s).
-/

theorem OMA.solution : type_of% @OMA.S_mo_53534.main := by
  intro h
  let s : OMA.S_mo_53534.W := Equiv.swap 0 1
  have hne : s ≠ 1 := by decide
  have hst : OMA.S_mo_53534.Stein 1 s := by
    rintro A ⟨g, h', N, _, _, _, hN, hNs, hA⟩
    have hN0 : N = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hN 0 0 le_rfl
      · exact hNs 1 0 (by decide)
      · exact hN 1 0 (by decide)
      · exact hN 1 1 le_rfl
    refine ⟨1, 1, 0, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · intro i j hij
      exact Matrix.one_apply_ne (ne_of_lt hij).symm
    · intro i j _
      rfl
    · intro i j _
      rfl
    · rw [hA, hN0]
      simp
  have hkl := (h 1 s).mpr hst {s}
  dsimp only at hkl
  rw [Set.image_singleton] at hkl
  have hCs : OMA.S_mo_53534.C s =
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ), 1) := by
    simp only [OMA.S_mo_53534.C, if_neg hne]
  have hC1 : OMA.S_mo_53534.C 1 = (1, 0) := by
    simp only [OMA.S_mo_53534.C, if_true]
  rw [hCs, hC1] at hkl
  have hvv : (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) : OMA.S_mo_53534.R) *
      AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) = 1 := by
    show LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = 1
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hmem := hkl (by
    intro p hp
    rw [Submodule.mem_span_singleton] at hp ⊢
    obtain ⟨r, rfl⟩ := hp
    refine ⟨r * AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ), Prod.ext ?_ ?_⟩
    · simp only [OMA.S_mo_53534.Tmul, Prod.smul_mk, smul_eq_mul]
      linear_combination r * hvv
    · simp only [OMA.S_mo_53534.Tmul, Prod.smul_mk, smul_eq_mul]
      ring) (Submodule.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
  rw [h2, zero_mul] at h1
  exact zero_ne_one h1
