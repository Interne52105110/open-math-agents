import OMAStatements.S_mo_225402
import Mathlib

/-!
Unfold the transforms. For each coset index t, swap the sums over x and y, then for fixed y
reindex x by x + signedIndex s y. The additive character splits the phase into a factor
depending on y only, and signedIndex s y * k equals y * signedIndex s k.
-/

open OMA.S_mo_225402 in
theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n _ a b s k
  have hσ : ∀ y : ZMod n, signedIndex s y * k = -(y * (-(signedIndex s k))) := by
    intro y
    cases s
    · show y * k = -(y * (-k))
      ring
    · show (-y) * k = -(y * (-(-k)))
      ring
  have key : ∀ t : Bool,
      ∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) *
          (∑ y : ZMod n, a t y * b (Bool.xor s t) (x + signedIndex s y)) =
        (∑ y : ZMod n, ZMod.stdAddChar (-(y * (-(signedIndex s k)))) * a t y) *
          (∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) * b (Bool.xor s t) x) := by
    intro t
    calc ∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) *
          (∑ y : ZMod n, a t y * b (Bool.xor s t) (x + signedIndex s y))
        = ∑ x : ZMod n, ∑ y : ZMod n, ZMod.stdAddChar (-(x * k)) *
          (a t y * b (Bool.xor s t) (x + signedIndex s y)) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y : ZMod n, ∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) *
          (a t y * b (Bool.xor s t) (x + signedIndex s y)) := Finset.sum_comm
      _ = ∑ y : ZMod n, (ZMod.stdAddChar (-(y * (-(signedIndex s k)))) * a t y) *
          (∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) * b (Bool.xor s t) x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addRight (signedIndex s y)) _ _ (fun x => ?_)
          simp only [Equiv.coe_addRight]
          have h1 : (ZMod.stdAddChar (-(x * k)) : ℂ) =
              ZMod.stdAddChar (-(y * (-(signedIndex s k)))) *
                ZMod.stdAddChar (-((x + signedIndex s y) * k)) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            rw [← hσ]
            ring
          rw [h1]
          ring
      _ = (∑ y : ZMod n, ZMod.stdAddChar (-(y * (-(signedIndex s k)))) * a t y) *
          (∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) * b (Bool.xor s t) x) :=
          (Finset.sum_mul _ _ _).symm
  simp only [ZMod.dft_apply, smul_eq_mul, correlation]
  rw [← Finset.sum_congr rfl fun t _ => key t]
  calc ∑ x : ZMod n, ZMod.stdAddChar (-(x * k)) *
        ∑ t : Bool, ∑ y : ZMod n, a t y * b (Bool.xor s t) (x + signedIndex s y)
      = ∑ x : ZMod n, ∑ t : Bool, ZMod.stdAddChar (-(x * k)) *
        ∑ y : ZMod n, a t y * b (Bool.xor s t) (x + signedIndex s y) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = _ := Finset.sum_comm
