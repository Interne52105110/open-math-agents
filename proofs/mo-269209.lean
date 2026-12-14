import OMAStatements.S_mo_269209
import Mathlib

/-!
Restrict a gauge transformation to the section with second coordinate one.
Conjugating by the second coordinate gives its inverse on the quotient.
-/

open OMA.S_mo_269209 in
theorem OMA.solution : type_of% @OMA.S_mo_269209.main := by
  intro H G _ _ _ _ _ _ K ρ
  let q := Quotient.mk (bundleSetoid K ρ)
  let a : gaugeGroup K ρ → kInvariantMaps K ρ := fun f =>
    ⟨⟨fun h => f.val (q (h, 1)), f.val.continuous.comp
      ((continuous_quot_mk (r := (bundleSetoid K ρ).r)).comp (continuous_id.prodMk continuous_const))⟩, by
      intro h k
      have e : q (h * k.val, 1) = rightAct K ρ (q (h, 1)) (ρ k) := by
        change q _ = q (h, 1 * ρ k)
        exact Quotient.sound ⟨k, by simp, by simp⟩
      exact (congrArg f.val e).trans (f.property _ _)⟩
  let b : kInvariantMaps K ρ → gaugeGroup K ρ := fun α => by
    let g : H × G → G := fun p => p.2⁻¹ * α.val p.1 * p.2
    have hg : ∀ x y, (bundleSetoid K ρ).r x y → g x = g y := by
      rintro x y ⟨k, h, h'⟩
      have e := α.property x.1 k⁻¹
      simp only [Subgroup.coe_inv, map_inv, inv_inv] at e
      simp [g, h, h', e, mul_assoc]
    refine ⟨⟨Quotient.lift g hg, continuous_quot_lift hg ?_⟩, ?_⟩
    · exact (continuous_snd.inv.mul (α.val.continuous.comp continuous_fst)).mul continuous_snd
    · intro p t
      induction p using Quotient.ind with
      | _ x =>
        change g (x.1, x.2 * t) = t⁻¹ * g x * t
        simp [g, mul_assoc]
  refine ⟨{ toFun := a, invFun := b, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    induction p using Quotient.ind with
    | _ x =>
      change x.2⁻¹ * f.val (q (x.1, 1)) * x.2 = f.val (q x)
      rw [← f.property (q (x.1, 1)) x.2]
      change f.val (q (x.1, 1 * x.2)) = _
      rw [one_mul]
  · intro α
    apply Subtype.ext
    apply ContinuousMap.ext
    intro h
    change (1 : G)⁻¹ * α.val h * 1 = α.val h
    simp
  · intro f g
    rfl
