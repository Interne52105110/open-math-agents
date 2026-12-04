import OMAStatements.S_mo_224928
import Mathlib

/-!
Counterexample with quaternions: A = U = i = diag(I, -I) and V = (1 + i + j + k)/2.
Conjugation by V sends A to W = j, conjugation by U fixes A and negates W, so the cocycle
identity for U, V would give -W - A = W - A, which fails at entry (0, 1).
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_224928.main := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A = !![Complex.I, 0; 0, -Complex.I] :=
    ⟨_, rfl⟩
  obtain ⟨Vm, hVm⟩ : ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V = !![(1 + Complex.I) / 2, (1 + Complex.I) / 2; (-1 + Complex.I) / 2, (1 - Complex.I) / 2] :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin 2) (Fin 2) ℂ, W = !![0, 1; -1, 0] := ⟨_, rfl⟩
  have hAs : Aᴴ = !![-Complex.I, 0; 0, Complex.I] := by
    rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hVs : Vmᴴ = !![(1 - Complex.I) / 2, (-1 - Complex.I) / 2;
      (1 - Complex.I) / 2, (1 + Complex.I) / 2] := by
    rw [hVm]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]
  have hAA : A * Aᴴ = 1 := by
    rw [hAs, hA, mul_fin_two, one_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdA : A.det = 1 := by rw [hA, det_fin_two_of]; simp
  have hVV : Vm * Vmᴴ = 1 := by
    rw [hVs, hVm, mul_fin_two, one_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]
  have hdV : Vm.det = 1 := by rw [hVm, det_fin_two_of]; norm_num [Complex.ext_iff]
  have hAG : A ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
    exact ⟨hAA, hdA⟩
  have hVG : Vm ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
    exact ⟨hVV, hdV⟩
  have hAc : A * A * Aᴴ = A := by rw [Matrix.mul_assoc, hAA, Matrix.mul_one]
  have hVW : Vm * A * Vmᴴ = W := by
    rw [hVs, hVm, hA, hW, mul_fin_two, mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]
  have hAW : A * W * Aᴴ = -W := by
    rw [hAs, hA, hW, mul_fin_two, mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hAs, hA]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [hA, trace_fin_two_of]; simp
  · intro hc
    have h := hc ⟨A, hAG⟩ ⟨Vm, hVG⟩
    simp only [OMA.S_mo_224928.generator] at h
    change (A * Vm) * A * (A * Vm)ᴴ - A = Vmᴴ * (A * A * Aᴴ - A) * Vm + (Vm * A * Vmᴴ - A) at h
    rw [hAc, sub_self, Matrix.mul_zero, Matrix.zero_mul, zero_add, hVW, conjTranspose_mul] at h
    have h2 : A * Vm * A * (Vmᴴ * Aᴴ) = -W := by
      rw [← hAW, ← hVW]; simp only [Matrix.mul_assoc]
    rw [h2, sub_left_inj] at h
    have h3 := congrFun (congrFun h 0) 1
    rw [hW] at h3
    norm_num at h3
