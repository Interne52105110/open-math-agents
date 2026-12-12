import OMAStatements.S_mo_319770
import Mathlib

/-!
Part 1: entrywise conjugation is the ring endomorphism `(starRingEnd ℂ).mapMatrix`; it
commutes with `star`, preserves `det` up to conjugation, so it maps `SU(n)` to itself, and it
is an involution. Part 2: for `A ∈ SU(2)`, `star A = A⁻¹ = adjugate A`, which gives
`conj a₀₀ = a₁₁`, `conj a₀₁ = -a₁₀`, ..., and then `J A J⁻¹ = conj A` for
`J = !![0, 1; -1, 0]` by direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319770.main := by
  refine ⟨fun n => ?_, ?_⟩
  · have hmem : ∀ A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ,
        (starRingEnd ℂ).mapMatrix A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
      intro A hA
      rw [Matrix.mem_specialUnitaryGroup_iff] at hA ⊢
      obtain ⟨hU, hD⟩ := hA
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
        have hs : star ((starRingEnd ℂ).mapMatrix A) = (starRingEnd ℂ).mapMatrix (star A) := by
          ext i j
          rfl
        rw [hs, ← map_mul, hU, map_one]
      · rw [← RingHom.map_det, hD, map_one]
    have hinv : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (starRingEnd ℂ).mapMatrix ((starRingEnd ℂ).mapMatrix A) = A := by
      intro A
      ext i j
      simp
    let φ : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
      { toFun := fun A => ⟨(starRingEnd ℂ).mapMatrix A, hmem A A.2⟩
        invFun := fun A => ⟨(starRingEnd ℂ).mapMatrix A, hmem A A.2⟩
        left_inv := fun A => Subtype.ext (hinv A)
        right_inv := fun A => Subtype.ext (hinv A)
        map_mul' := fun A B => Subtype.ext (map_mul _ _ _) }
    exact ⟨φ, fun A => rfl, fun A => Subtype.ext (hinv A)⟩
  · have hJ : !![(0 : ℂ), 1; -1, 0] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [Matrix.det_fin_two_of]
        norm_num
    refine ⟨⟨_, hJ⟩, fun A => ?_⟩
    obtain ⟨B, hB⟩ := A
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hB
    obtain ⟨hU, hD⟩ := hB
    have hadj : star B = B.adjugate := by
      rw [← Matrix.inv_eq_right_inv hU, Matrix.inv_def, hD, Ring.inverse_one, one_smul]
    have e00 : (starRingEnd ℂ) (B 0 0) = B 1 1 := by
      have h := congrFun (congrFun hadj 0) 0
      simpa [Matrix.adjugate_fin_two] using h
    have e01 : (starRingEnd ℂ) (B 0 1) = -B 1 0 := by
      have h := congrFun (congrFun hadj 1) 0
      simpa [Matrix.adjugate_fin_two] using h
    have e10 : (starRingEnd ℂ) (B 1 0) = -B 0 1 := by
      have h := congrFun (congrFun hadj 0) 1
      simpa [Matrix.adjugate_fin_two] using h
    have e11 : (starRingEnd ℂ) (B 1 1) = B 0 0 := by
      have h := congrFun (congrFun hadj 1) 1
      simpa [Matrix.adjugate_fin_two] using h
    show !![(0 : ℂ), 1; -1, 0] * B * star !![(0 : ℂ), 1; -1, 0] = B.map (starRingEnd ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, e00, e01, e10, e11]
