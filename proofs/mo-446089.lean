import OMAStatements.S_mo_446089
import Mathlib

/-!
All parts are direct computations: the shear is additive with inverse the opposite shear
(componentwise `ring`), the constant class `1` gives a nonzero horizontal component for
`g > 1`, coboundaries are crossed homomorphisms (using additivity of the action on
differences) and vanish on trivially acting elements, and `(2g - 2) γ = -w - w` for
`w = -(g - 1) γ`.
-/

open OMA.S_mo_446089 in
theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      refine Prod.ext rfl (funext fun i => ?_)
      show x.2 i + y.2 i + (x.1 + y.1) * γ i = (x.2 i + x.1 * γ i) + (y.2 i + y.1 * γ i)
      ring
    · intro x
      refine Prod.ext rfl (funext fun i => ?_)
      show x.2 i + x.1 * γ i + x.1 * (-γ i) = x.2 i
      ring
    · intro x
      refine Prod.ext rfl (funext fun i => ?_)
      show x.2 i + x.1 * (-γ i) + x.1 * γ i = x.2 i
      ring
    · refine Prod.ext rfl (funext fun i => ?_)
      show (0 : Int) + (2 - 2 * (g : Int)) * (-γ i) = (2 * (g : Int) - 2) * γ i
      ring
  · intro g hg
    refine ⟨fun _ => 1, ?_⟩
    intro h
    have h2 := congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
    have h3 : (0 : Int) + (2 - 2 * (g : Int)) * (-1) = 0 := h2
    omega
  · intro G _ H _ M k v hk
    have hsub : ∀ (g : G) (a b : H), M.act g (a - b) = M.act g a - M.act g b := by
      intro g a b
      have h1 := M.act_add g (a - b) b
      rw [sub_add_cancel] at h1
      rw [h1, add_sub_cancel_right]
    refine ⟨?_, ?_⟩
    · intro g h
      show k (g * h) + (M.act (g * h) v - v) =
        k g + (M.act g v - v) + M.act g (k h + (M.act h v - v))
      rw [hk g h, M.act_add, hsub, M.act_mul]
      abel
    · intro h
      exact ⟨v, by abel⟩
  · intro G _ H _ M k h htriv hk hprin
    obtain ⟨v, hv⟩ := hprin
    apply hk
    rw [hv h, htriv v, sub_self]
  · intro g γ
    refine ⟨fun i => -(((g : Int) - 1) * γ i), fun i => ?_⟩
    show (2 * (g : Int) - 2) * γ i = -(-(((g : Int) - 1) * γ i)) - -(((g : Int) - 1) * γ i)
    ring
