import OMAStatements.S_mo_372127
import Mathlib

/-!
Compute the expansions explicitly: `expand relation₁ = yx - xy - x`, `expand relation₂ = yx - xy - y`
(with `y = true`, `x = false`), and `expand (relation₁ - relation₂) = y - x`. The coefficients are then
read off with `Finsupp.single_apply`, using the lengths of the explicit words.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  classical
  let _ : LieRing OMA.S_mo_372127.WordAlgebra := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ OMA.S_mo_372127.WordAlgebra := LieAlgebra.ofAssociativeAlgebra
  have ea : ∀ b : Bool, OMA.S_mo_372127.expand (OMA.S_mo_372127.letter b) =
      MonoidAlgebra.single (FreeMonoid.of b) (1 : ℚ) := fun b =>
    FreeLieAlgebra.lift_of_apply _ _
  have eb : OMA.S_mo_372127.expand ⁅OMA.S_mo_372127.letter true, OMA.S_mo_372127.letter false⁆ =
      MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : ℚ) := by
    rw [LieHom.map_lie, ea, ea]
    show _ * _ - _ * _ = _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
  have e3 : OMA.S_mo_372127.relation₁ - OMA.S_mo_372127.relation₂ =
      OMA.S_mo_372127.letter true - OMA.S_mo_372127.letter false := by
    unfold OMA.S_mo_372127.relation₁ OMA.S_mo_372127.relation₂
    abel
  have e1 : OMA.S_mo_372127.expand OMA.S_mo_372127.relation₁ =
      MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of false) (1 : ℚ) := by
    unfold OMA.S_mo_372127.relation₁
    rw [map_sub, eb, ea]
  have e2 : OMA.S_mo_372127.expand OMA.S_mo_372127.relation₂ =
      MonoidAlgebra.single (FreeMonoid.of true * FreeMonoid.of false) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ) := by
    unfold OMA.S_mo_372127.relation₂
    rw [map_sub, eb, ea]
  have e4 : OMA.S_mo_372127.expand (OMA.S_mo_372127.relation₁ - OMA.S_mo_372127.relation₂) =
      MonoidAlgebra.single (FreeMonoid.of true) (1 : ℚ) -
        MonoidAlgebra.single (FreeMonoid.of false) (1 : ℚ) := by
    rw [e3, map_sub, ea, ea]
  have l2a : (FreeMonoid.of true * FreeMonoid.of false).length = 2 := rfl
  have l2b : (FreeMonoid.of false * FreeMonoid.of true).length = 2 := rfl
  have l1 : ∀ b : Bool, (FreeMonoid.of b).length = 1 := fun _ => rfl
  have n1 : (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ≠
      FreeMonoid.of false * FreeMonoid.of true := by
    intro h; have := congrArg FreeMonoid.toList h; simp at this
  have n2 : (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ≠ FreeMonoid.of false := by
    intro h; have := congrArg FreeMonoid.toList h; simp at this
  have n3 : (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ≠ FreeMonoid.of true := by
    intro h; have := congrArg FreeMonoid.toList h; simp at this
  have n4 : (FreeMonoid.of true : FreeMonoid Bool) ≠ FreeMonoid.of false := by
    intro h; have := congrArg FreeMonoid.toList h; simp at this
  have ne : ∀ (w u : FreeMonoid Bool) (d : ℕ), u.length ≤ d → d < w.length → u ≠ w := by
    intro w u d hu hw h
    rw [h] at hu
    omega
  have hw1 : (OMA.S_mo_372127.word [true, false]) = FreeMonoid.of true * FreeMonoid.of false := rfl
  refine ⟨⟨fun w hw => ?_, ⟨_, l2a, ?_⟩⟩, ⟨fun w hw => ?_, ⟨_, l2a, ?_⟩⟩, ?_, ?_, e3,
    ⟨fun w hw => ?_, ⟨_, l1 true, ?_⟩⟩⟩
  · rw [e1]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_neg (ne w _ 2 l2a.le hw), if_neg (ne w _ 2 l2b.le hw), if_neg (ne w _ 2 ((l1 _).le.trans (Nat.le_succ 1)) hw)]
    norm_num
  · rw [e1]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_pos trivial, if_neg (Ne.symm n1), if_neg (Ne.symm n2)]
    norm_num
  · rw [e2]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_neg (ne w _ 2 l2a.le hw), if_neg (ne w _ 2 l2b.le hw), if_neg (ne w _ 2 ((l1 _).le.trans (Nat.le_succ 1)) hw)]
    norm_num
  · rw [e2]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_pos trivial, if_neg (Ne.symm n1), if_neg (Ne.symm n3)]
    norm_num
  · rw [e1, hw1]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_pos trivial, if_neg (Ne.symm n1), if_neg (Ne.symm n2)]
    norm_num
  · rw [e2, hw1]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_pos trivial, if_neg (Ne.symm n1), if_neg (Ne.symm n3)]
    norm_num
  · rw [e4]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_neg (ne w _ 1 (l1 true).le hw), if_neg (ne w _ 1 (l1 false).le hw)]
    norm_num
  · rw [e4]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply]
    rw [if_pos trivial, if_neg (Ne.symm n4)]
    norm_num
