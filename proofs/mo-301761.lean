import OMAStatements.S_mo_301761
import Mathlib

/-!
Cast the matrices to rational units. Their action preserves nonzero vectors and scalar equivalence, and the inverse matrix gives the inverse on classes.
-/

open OMA.S_mo_301761 in
theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · let G := Matrix.GeneralLinearGroup (Fin 2) ℤ
    let V := {v : Fin 2 → ℚ // v ≠ 0}
    let M : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)
    let T (A : G) (v : V) : V := ⟨(M A).val.mulVec v.val, by
      intro h
      apply v.property
      have hh := congrArg (fun w => (M A).inv.mulVec w) h
      change (M A).inv.mulVec ((M A).val.mulVec v.val) = (M A).inv.mulVec 0 at hh
      rw [Matrix.mulVec_mulVec, (M A).inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
      exact hh⟩
    have hr (A : G) : ∀ a b, ratProjSetoid.r a b → ratProjSetoid.r (T A a) (T A b) := by
      rintro a b ⟨c, hc, he⟩
      refine ⟨c, hc, ?_⟩
      change (M A).val.mulVec a.val = c • (M A).val.mulVec b.val
      rw [he, Matrix.mulVec_smul]
    let F (A : G) : P1Q → P1Q := Quotient.map (T A) (hr A)
    have one (x : P1Q) : F 1 x = x := by
      refine Quotient.inductionOn x fun v => ?_
      change Quotient.mk ratProjSetoid (T 1 v) = Quotient.mk ratProjSetoid v
      apply congrArg (Quotient.mk ratProjSetoid)
      apply Subtype.ext
      change (M 1).val.mulVec v.val = v.val
      rw [map_one]
      exact Matrix.one_mulVec _
    have mul (A B : G) (x : P1Q) : F (A*B) x = F A (F B x) := by
      refine Quotient.inductionOn x fun v => ?_
      change Quotient.mk ratProjSetoid (T (A*B) v) = Quotient.mk ratProjSetoid (T A (T B v))
      apply congrArg (Quotient.mk ratProjSetoid)
      apply Subtype.ext
      change (M (A*B)).val.mulVec v.val = (M A).val.mulVec ((M B).val.mulVec v.val)
      rw [Matrix.mulVec_mulVec, map_mul]
      rfl
    let φ : G →* Equiv.Perm P1Q :=
      { toFun := fun A => ⟨F A, F A⁻¹, fun x => by rw [← mul, inv_mul_cancel, one],
          fun x => by rw [← mul, mul_inv_cancel, one]⟩
        map_one' := Equiv.ext one
        map_mul' := fun A B => Equiv.ext (mul A B) }
    refine ⟨φ, ?_, fun _ _ _ => rfl⟩
    apply Equiv.ext
    intro x
    refine Quotient.inductionOn x fun v => ?_
    change Quotient.mk ratProjSetoid (T (-1) v) = Quotient.mk ratProjSetoid v
    apply Quotient.sound
    refine ⟨-1, by norm_num, ?_⟩
    have hm : (M (-1)).val = -1 := by
      ext i j
      change ((-1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = _
      simp [Matrix.one_apply]
    change (M (-1)).val.mulVec v.val = (-1 : ℚ) • v.val
    rw [hm, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]
