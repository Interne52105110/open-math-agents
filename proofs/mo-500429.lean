import OMAStatements.S_mo_500429
import Mathlib

/-!
Place a single nonzero module in degree one. At shift zero the left side
contains its identity, while every summand on the right vanishes.
-/

open OMA.S_mo_500429 CategoryTheory CategoryTheory.Abelian in
open scoped ZeroObject in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := by
  intro h
  let M : ℤ → ModuleCat.{0} ℤ := fun i => if i = 1 then ModuleCat.of ℤ ℤ else 0
  let J := {ij : ℤ × ℤ // ij.1 + ij.2 = 0}
  have small : ∀ j : J, Subsingleton (Ext (M j.val.1) (M j.val.2) 0) := by
    rintro ⟨⟨a,b⟩, hab⟩
    change a + b = 0 at hab
    change Subsingleton (Ext (M a) (M b) 0)
    constructor
    intro x y
    apply Ext.homEquiv₀.injective
    by_cases ha : a = 1
    · have hb : b ≠ 1 := by omega
      revert x y
      rw [show M b = 0 by simp [M, hb]]
      exact fun _ _ => Subsingleton.elim _ _
    · revert x y
      rw [show M a = 0 by simp [M, ha]]
      exact fun _ _ => Subsingleton.elim _ _
  obtain ⟨e⟩ := h ℤ M M 0 0
  have sm : Subsingleton (GradedExt M M 0 0) := e.injective.subsingleton
  unfold GradedExt at sm
  rw [show (fun i => M (i + 0)) = M by simp] at sm
  have sh : Subsingleton (Discrete.functor M ⟶ Discrete.functor M) :=
    Ext.homEquiv₀.symm.injective.subsingleton
  have eq := NatTrans.congr_app (sh.elim (𝟙 _) 0) (Discrete.mk 1)
  change 𝟙 (M 1) = 0 at eq
  rw [show M 1 = ModuleCat.of ℤ ℤ by simp [M]] at eq
  have bad := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ)) eq
  exact one_ne_zero (show (1 : ℤ) = 0 from bad)
