import OMAStatements.S_mo_249091
import Mathlib

/-!
The twisted orbit map has equal values exactly on left cosets of the fixed subgroup.
The twisted action is a composition of two translations.
-/

open OMA.S_mo_249091 in
theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  constructor
  · intro G _ σ _
    let F (x : G) := x * (σ x)⁻¹
    have eq (x y : G) : F x = F y ↔ x⁻¹ * y ∈ fixedSubgroup σ := by
      change x * (σ x)⁻¹ = y * (σ y)⁻¹ ↔ σ (x⁻¹ * y) = x⁻¹ * y
      rw [map_mul, map_inv]
      constructor
      · intro h
        have e := congrArg (fun z => x⁻¹ * z * σ y) h
        group at e
        simpa only [zpow_neg_one] using e
      · intro h
        have e := congrArg (fun z => x * z * (σ y)⁻¹) h
        group at e
        simpa only [zpow_neg_one] using e
    refine ⟨Quotient.lift F (fun x y h => (eq x y).mpr (QuotientGroup.leftRel_apply.mp h)), fun _ => rfl, ?_, ?_⟩
    · intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y => exact fun h => QuotientGroup.eq.mpr ((eq x y).mp h)
    · intro h g
      change F (h * g) = h * F g * (σ h)⁻¹
      simp [F, mul_assoc]
  · intro G _ _ σ hl hr h
    apply Isometry.of_dist_eq
    intro x y
    exact (hr _ _ _).trans (hl _ _ _)
