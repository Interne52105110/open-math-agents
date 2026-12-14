import OMAStatements.S_mo_110910
import Mathlib

/-!
Use the trivial group acting on two copies of the 2-adic field.
The coordinate summands are complementary, but multiplication by
every power of two is surjective, so all reductions are zero.
-/

open OMA.S_mo_110910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  let R := MonoidAlgebra ℤ_[2] Unit
  let φ : R →ₐ[ℤ_[2]] ℚ_[2] := MonoidAlgebra.lift ℤ_[2] ℚ_[2] Unit 1
  let _ : Module R ℚ_[2] := Module.compHom ℚ_[2] φ.toRingHom
  let M := ℚ_[2] × ℚ_[2]
  have hd : Decomposable R M := by
    refine ⟨_, _, ?_, ?_, LinearMap.isCompl_range_inl_inr (R := R)
      (M := ℚ_[2]) (M₂ := ℚ_[2])⟩
    · intro he
      have hm : ((1, 0) : M) ∈ LinearMap.range (LinearMap.inl R ℚ_[2] ℚ_[2]) := ⟨1, rfl⟩
      rw [he] at hm
      simp at hm
    · intro he
      have hm : ((0, 1) : M) ∈ LinearMap.range (LinearMap.inr R ℚ_[2] ℚ_[2]) := ⟨1, rfl⟩
      rw [he] at hm
      simp at hm
  obtain ⟨k, _, U, _, hu, _, _⟩ := (h 2 Unit M).1.mp hd
  have ht : pPowerSubmodule R M 2 k = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x, y⟩
    refine ⟨(x / 2 ^ k, y / 2 ^ k), ?_⟩
    change (2 ^ k : ℕ) • ((x / 2 ^ k, y / 2 ^ k) : M) = (x, y)
    have hc (z : ℚ_[2]) : (2 ^ k : ℕ) • (z / 2 ^ k) = z := by
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (2 : ℚ_[2]) ≠ 0))
    exact Prod.ext (hc x) (hc y)
  apply hu
  apply eq_bot_iff.mpr
  intro x _
  change x = 0
  refine Submodule.Quotient.induction_on _ x fun y => ?_
  rw [Submodule.Quotient.mk_eq_zero, ht]
  trivial
