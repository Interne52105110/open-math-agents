import OMAStatements.S_mo_463585
import Mathlib

/-!
Actions: direct computation. Integrals: change variables with left invariance
(`integral_mul_left_eq_self`) and inversion invariance (`integral_inv_eq_self`).
Finitely supported case: `∑_x α x • R_{x⁻¹} β = β * α` and `∑_x α x • R_x β = β * α̌`
(swap the two `Finsupp.sum`s), then push `t ∘ S` through the sum. Last part: the regular
representation of `Multiplicative ℤ`, `α = δ_g`, `β = δ_1`, `t = ev_g` gives `0 ≠ 1`.
-/

open OMA.S_mo_463585 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_463585.main := by
  have KA : ∀ {G : Type} [Group G] (α β : G →₀ ℂ),
      ∑ x ∈ α.support, α x • rightTransFinsupp x⁻¹ β = convFinsupp β α := by
    intro G _ α β
    unfold convFinsupp
    rw [Finsupp.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show α x • rightTransFinsupp x⁻¹ β = β.sum (fun u b => Finsupp.single (u * x) (b * α x))
    unfold rightTransFinsupp
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain, Finsupp.smul_sum]
    refine Finsupp.sum_congr (fun u _ => ?_)
    simp only [Finsupp.smul_single, smul_eq_mul, Equiv.coe_mulRight, inv_inv, mul_comm (α x)]
  have KB : ∀ {G : Type} [Group G] (α β : G →₀ ℂ),
      ∑ x ∈ α.support, α x • rightTransFinsupp x β = convFinsupp β (reflectFinsupp α) := by
    intro G _ α β
    unfold convFinsupp reflectFinsupp
    simp only [Finsupp.sum_equivMapDomain]
    rw [Finsupp.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show α x • rightTransFinsupp x β =
      β.sum (fun u b => Finsupp.single (u * (Equiv.inv G) x) (b * α x))
    unfold rightTransFinsupp
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain, Finsupp.smul_sum]
    refine Finsupp.sum_congr (fun u _ => ?_)
    simp only [Finsupp.smul_single, smul_eq_mul, Equiv.coe_mulRight, Equiv.inv_apply,
      mul_comm (α x)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ g₁ g₂ η
    constructor
    · funext y
      show η (y * 1) = η y
      rw [mul_one]
    · funext y
      show η (y * (g₁ * g₂)) = η (y * g₁ * g₂)
      rw [mul_assoc]
  · intro G V _ _ _ π g₁ g₂ t
    constructor
    · refine LinearMap.ext (fun x => ?_)
      show t (π 1⁻¹ x) = t x
      rw [inv_one, map_one, Module.End.one_apply]
    · refine LinearMap.ext (fun x => ?_)
      show t (π (g₁ * g₂)⁻¹ x) = t (π g₂⁻¹ (π g₁⁻¹ x))
      rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  · intro G _ _ _ _ μ _ _ α β y
    constructor
    · calc ∫ x, α x * rightTrans x⁻¹ β y ∂μ
            = ∫ x, (fun w => β (y * w) * α w⁻¹) x⁻¹ ∂μ := by
              congr 1
              funext x
              show α x * β (y * x⁻¹) = β (y * x⁻¹) * α x⁻¹⁻¹
              rw [inv_inv, mul_comm (α x)]
        _ = ∫ w, β (y * w) * α w⁻¹ ∂μ := integral_inv_eq_self (fun w => β (y * w) * α w⁻¹) μ
        _ = ∫ w, (fun u => β u * α (u⁻¹ * y)) (y * w) ∂μ := by
              congr 1
              funext w
              show β (y * w) * α w⁻¹ = β (y * w) * α ((y * w)⁻¹ * y)
              rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        _ = conv μ β α y := integral_mul_left_eq_self (fun u => β u * α (u⁻¹ * y)) y
    · calc ∫ x, α x * rightTrans x β y ∂μ
            = ∫ w, (fun u => β u * reflect α (u⁻¹ * y)) (y * w) ∂μ := by
              congr 1
              funext w
              show α w * β (y * w) = β (y * w) * α ((y * w)⁻¹ * y)⁻¹
              rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_comm (α w)]
        _ = conv μ β (reflect α) y :=
              integral_mul_left_eq_self (fun u => β u * reflect α (u⁻¹ * y)) y
  · intro G V _ _ _ _ μ π S t α β hS
    constructor
    · congr 1
      funext x
      show α x * t (π x⁻¹ (S β)) = α x * t (S (rightTrans x⁻¹ β))
      rw [hS]
    · congr 1
      funext x
      rw [hS]
  · intro G V _ _ _ π S t α β hS
    constructor
    · rw [← KA α β, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul]
      show α x * t (π x⁻¹ (S β)) = α x * t (S (rightTransFinsupp x⁻¹ β))
      rw [hS]
    · rw [← KB α β, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul, hS]
  · let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    let π : Multiplicative ℤ →* ((Multiplicative ℤ →₀ ℂ) →ₗ[ℂ] (Multiplicative ℤ →₀ ℂ)) :=
      { toFun := fun h => Finsupp.lmapDomain ℂ ℂ (fun y => y * h⁻¹)
        map_one' := by
          show Finsupp.lmapDomain ℂ ℂ (fun y : Multiplicative ℤ => y * 1⁻¹) = 1
          have e : (fun y : Multiplicative ℤ => y * 1⁻¹) = id := funext fun y => by
            show y * 1⁻¹ = y
            rw [inv_one, mul_one]
          rw [e, Finsupp.lmapDomain_id, Module.End.one_eq_id]
        map_mul' := fun a b => by
          show Finsupp.lmapDomain ℂ ℂ (fun y : Multiplicative ℤ => y * (a * b)⁻¹) =
            Finsupp.lmapDomain ℂ ℂ (fun y => y * a⁻¹) * Finsupp.lmapDomain ℂ ℂ (fun y => y * b⁻¹)
          have e : (fun y : Multiplicative ℤ => y * (a * b)⁻¹) =
              (fun y => y * a⁻¹) ∘ (fun y => y * b⁻¹) := funext fun y => by
            show y * (a * b)⁻¹ = y * b⁻¹ * a⁻¹
            rw [mul_inv_rev, mul_assoc]
          rw [e, Finsupp.lmapDomain_comp, Module.End.mul_eq_comp] }
    have hS : ∀ (h : Multiplicative ℤ) (η : Multiplicative ℤ →₀ ℂ),
        (LinearMap.id : (Multiplicative ℤ →₀ ℂ) →ₗ[ℂ] (Multiplicative ℤ →₀ ℂ))
          (rightTransFinsupp h η) = π h η := by
      intro h η
      show Finsupp.equivMapDomain (Equiv.mulRight h⁻¹) η =
        Finsupp.lmapDomain ℂ ℂ (fun y => y * h⁻¹) η
      rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.lmapDomain_apply, Equiv.coe_mulRight]
    have hgg : (1 : Multiplicative ℤ) ≠ g * g := by decide
    have hL : (rightTransFinsupp g (Finsupp.single (1 : Multiplicative ℤ) (1 : ℂ))) g = 0 := by
      show (Finsupp.single (1 : Multiplicative ℤ) (1 : ℂ)) (g * g⁻¹⁻¹) = 0
      rw [inv_inv, Finsupp.single_apply, if_neg hgg]
    have hR : (convFinsupp (Finsupp.single (1 : Multiplicative ℤ) (1 : ℂ))
        (Finsupp.single g 1)) g = 1 := by
      unfold convFinsupp
      rw [Finsupp.sum_single_index, Finsupp.sum_single_index, one_mul, one_mul,
        Finsupp.single_eq_same]
      · simp
      · simp
    refine ⟨Multiplicative ℤ, inferInstance, Multiplicative ℤ →₀ ℂ, inferInstance, inferInstance,
      π, LinearMap.id, Finsupp.lapply g, Finsupp.single g 1, Finsupp.single 1 1, hS, ?_⟩
    rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul, LinearMap.id_apply, LinearMap.id_apply,
      Finsupp.lapply_apply, Finsupp.lapply_apply, hL, hR]
    exact zero_ne_one
