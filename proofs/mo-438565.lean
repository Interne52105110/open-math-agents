import OMAStatements.S_mo_438565
import Mathlib

/-!
Counterexample p = 2, A = ZMod 2, s = 1. ZMod 2 is a field, so its only maximal ideal is the
zero ideal and both infinite products have a single factor. The left factor is
1 - 2 ^ (-f) < 1, while the right factor is (1 - c⁻¹)⁻¹ > 1 because the residue field has
c > 1 elements.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438565.main) := by
  intro h
  have h1 := h 2 (ZMod 2) 1
  let b0 : {I : Ideal (ZMod 2) // I.IsMaximal} := ⟨⊥, Ideal.bot_isMaximal⟩
  have hb : ∀ b' : {I : Ideal (ZMod 2) // I.IsMaximal}, b' = b0 := fun b' =>
    Subtype.ext ((Ideal.eq_bot_or_top b'.val).resolve_right b'.property.ne_top)
  rw [tprod_eq_mulSingle b0 (fun b' hb' => absurd (hb b') hb'),
    tprod_eq_mulSingle b0 (fun b' hb' => absurd (hb b') hb')] at h1
  have hfin : Finite (ZMod 2 ⧸ b0.val) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hnt : Nontrivial (ZMod 2 ⧸ b0.val) :=
    Ideal.Quotient.nontrivial_iff.mpr b0.property.ne_top
  have hc : (1 : ℝ) < (Nat.card (ZMod 2 ⧸ b0.val) : ℝ) := by
    exact_mod_cast Finite.one_lt_card
  have hL : (0 : ℝ) < ((2 : ℕ) : ℝ) ^
      (-1 * (Module.finrank (ZMod 2) (ZMod 2 ⧸ b0.val) : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hR : (1 : ℝ) < (1 - (Nat.card (ZMod 2 ⧸ b0.val) : ℝ) ^ (-1 : ℝ))⁻¹ := by
    rw [Real.rpow_neg_one]
    have hpos : 0 < (Nat.card (ZMod 2 ⧸ b0.val) : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hlt : (Nat.card (ZMod 2 ⧸ b0.val) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    rw [one_lt_inv₀ (by linarith)]
    linarith
  exact absurd h1 (ne_of_lt ((sub_lt_self 1 hL).trans hR))
