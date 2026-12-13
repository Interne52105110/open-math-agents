import OMAStatements.S_mo_397360
import Mathlib

/-!
Antisymmetry reduces left scaling to right scaling, where the action terms cancel.
For the array statement take the symmetric array itself.
-/

open OMA.S_mo_397360 in
theorem OMA.solution : type_of% @OMA.S_mo_397360.main := by
  constructor
  · intro A V _ _ _ K
    have anti (X Y : V) : torsion K X Y = -torsion K Y X := by
      unfold torsion
      rw [K.br_antisymm X Y]
      abel
    have right (f : A) (X Y : V) : torsion K X (f • Y) = f • torsion K X Y := by
      unfold torsion
      rw [K.nabla_smul_right, K.nabla_smul_left, K.br_smul_right, smul_sub, smul_sub]
      abel
    refine ⟨anti, ?_, right, ?_, ?_⟩
    · intro f X Y
      rw [anti, right, anti X Y, smul_neg]
    · intro X Y h k
      simp [torsion, h, k]
    · intro X Y h k l
      simp [torsion, h, k, l]
  · intro n Γ
    constructor
    · intro h
      exact ⟨Γ, fun i j k => sub_eq_zero.mp (h i j k), fun _ _ _ => sub_self _⟩
    · rintro ⟨Q, h, e⟩ i j k
      exact sub_eq_zero.mpr ((sub_eq_zero.mp (e i j k)).trans
        ((h i j k).trans (sub_eq_zero.mp (e j i k)).symm))
