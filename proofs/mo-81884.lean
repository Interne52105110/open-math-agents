import OMAStatements.S_mo_81884
import Mathlib

/-!
Adjoin a fourth root of 5 to scale the linear coefficient from -1 to -5.
The discriminant valuation becomes 3 modulo 12 and cannot return to zero
over the rationals.
-/

open WeierstrassCurve in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81884.main) := by
  intro claim
  let A : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  let B : WeierstrassCurve ℚ := ⟨0, 0, 0, -5, 0⟩
  have ha : A.Δ = 64 := by norm_num [A, Δ, b₂, b₄, b₆, b₈]
  have hb : B.Δ = 5 ^ 3 * 64 := by norm_num [B, Δ, b₂, b₄, b₆, b₈]
  have ea : A.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [ha]; norm_num)⟩
  have eb : B.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [hb]; norm_num)⟩
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h64 : padicValRat 5 64 = 0 := by
    exact (padicValRat.of_nat (p := 5) (n := 64)).trans
      (by rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 64), Nat.cast_zero])
  have good : ∃ C : VariableChange ℚ, padicValRat 5 (C • A).Δ = 0 :=
    ⟨1, by rw [one_smul, ha, h64]⟩
  have bad : ¬ ∃ C : VariableChange ℚ, padicValRat 5 (C • B).Δ = 0 := by
    rintro ⟨C, h⟩
    have hu : (↑(C.u⁻¹) : ℚ) ≠ 0 := Units.ne_zero _
    have h5 : padicValRat 5 5 = 1 := padicValRat.self (by decide : 1 < 5)
    rw [variableChange_Δ, hb, padicValRat.mul (pow_ne_zero 12 hu) (by norm_num),
      padicValRat.pow, padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.pow, h5, h64] at h
    norm_num at h
    omega
  apply bad
  refine claim A B ea eb ?_ 5 hp.out good
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (5 : AlgebraicClosure ℚ) (by decide : 0 < 4)
  let L := IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))
  let y : L := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
  have hy : y ^ 4 = 5 := by
    apply L.val.injective
    rw [map_pow, map_ofNat]
    exact hx
  have hn : y ≠ 0 := by
    intro h
    rw [h] at hy
    norm_num at hy
  let u := Units.mk0 y hn
  refine ⟨L, inferInstance, inferInstance,
    IntermediateField.adjoin.finiteDimensional (show IsIntegral ℚ x from
      ⟨Polynomial.X ^ 4 - Polynomial.C 5,
        Polynomial.monic_X_pow_sub_C _ (by decide), by simp [hx]⟩),
    ⟨u⁻¹, 0, 0, 0⟩, ?_⟩
  have hu : (↑u : L) ^ 4 = 5 := hy
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, A, B, baseChange, WeierstrassCurve.map, hu]
