import OMAStatements.S_mo_356899
import Mathlib

/-!
The two endomorphism rings are told apart by whether `3 • 1 = 0`. In the quotient for `true`,
every element is killed by `3` (a finite check in `ZMod 9`), so `3 • 1 = 0` there. In the quotient
for `false`, the class of `(1, 1)` is not killed by `3`. A ring isomorphism would transport the
identity `3 • 1 = 0` from one side to the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356899.main := by
  have key : ∀ a b : ZMod 9, OMA.S_mo_356899.reduceThree a = OMA.S_mo_356899.reduceThree b →
      OMA.S_mo_356899.reduceThree ((3 : ℤ) • a) = 0 ∧
        (3 : ℤ) • b = (if true = true then (3 : ℤ) • a else -((3 : ℤ) • a)) := by
    decide +kernel
  have hT : (3 : ℤ) • (1 : Module.End ℤ
      (OMA.S_mo_356899.middlePullback ⧸ OMA.S_mo_356899.killedInBaerSum true)) = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (3 : ℤ) • Submodule.Quotient.mk p = (0 : _ ⧸ OMA.S_mo_356899.killedInBaerSum true)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact key p.val.1 p.val.2 p.property
  have hF : (3 : ℤ) • (1 : Module.End ℤ
      (OMA.S_mo_356899.middlePullback ⧸ OMA.S_mo_356899.killedInBaerSum false)) ≠ 0 := by
    intro h
    let p₀ : OMA.S_mo_356899.middlePullback := ⟨(1, 1), rfl⟩
    have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk p₀)
    change (3 : ℤ) • Submodule.Quotient.mk p₀ = (0 : _ ⧸ OMA.S_mo_356899.killedInBaerSum false)
      at h1
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
    have h2 : (3 : ℤ) • (1 : ZMod 9) =
        (if false = true then (3 : ℤ) • (1 : ZMod 9) else -((3 : ℤ) • (1 : ZMod 9))) := h1.2
    revert h2
    decide +kernel
  rintro ⟨e⟩
  apply hF
  apply e.injective
  rw [map_zsmul, map_one, map_zero]
  exact hT
