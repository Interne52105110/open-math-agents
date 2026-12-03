import OMAStatements.S_mo_408993
import Mathlib

/-!
For `T ≥ 1` the `(T + 1) ^ 2` lattice points `(a, b)` with `T ≤ a ≤ 2 T` and `0 ≤ b ≤ T` satisfy
`T ^ 2 ≤ a ^ 2 + b ^ 2 ≤ 5 T ^ 2 < 16 T ^ 2`, so they are atoms. Hence the total mass is at least
`(T + 1) ^ 2 / T ≥ T`, which tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  have key : ∀ T : ℕ, 0 < T → (T : ℝ) ≤ OMA.S_mo_408993.totalMass T := by
    intro T hT
    have hT' : (0 : ℤ) < T := by exact_mod_cast hT
    have hT2 : (0 : ℤ) < (T : ℤ) ^ 2 := by positivity
    have hsub : (Finset.Icc (T : ℤ) (2 * T)) ×ˢ (Finset.Icc (0 : ℤ) T) ⊆
        OMA.S_mo_408993.latticeAtoms T := by
      intro z hz
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      have h5 : (0 : ℤ) ≤ z.1 + T := by linarith
      have h6 : (0 : ℤ) ≤ 2 * T + z.1 := by linarith
      have h7 : (0 : ℤ) ≤ T + z.2 := by linarith
      have a1 : (T : ℤ) ^ 2 ≤ z.1 ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) h5]
      have a2 : z.1 ^ 2 ≤ 4 * (T : ℤ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h6]
      have a3 : z.2 ^ 2 ≤ (T : ℤ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h4) h7]
      have a4 : (0 : ℤ) ≤ z.2 ^ 2 := sq_nonneg z.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
          Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩,
        by linarith, by nlinarith⟩
    have hcard := Finset.card_le_card hsub
    have e1 : ((2 : ℤ) * T + 1 - T).toNat = T + 1 := by omega
    have e2 : ((T : ℤ) + 1 - 0).toNat = T + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, e1, e2] at hcard
    have hcard' : ((T : ℝ) + 1) * ((T : ℝ) + 1) ≤ ((OMA.S_mo_408993.latticeAtoms T).card : ℝ) := by
      exact_mod_cast hcard
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    unfold OMA.S_mo_408993.totalMass
    rw [le_div_iff₀ hTpos]
    nlinarith
  exact Filter.tendsto_atTop_mono (fun n => key (n + 1) (Nat.succ_pos n))
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
