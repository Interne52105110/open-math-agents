import OMAStatements.S_mo_422682
import Mathlib

/-!
Disproof. Take a group G with two elements. In `Action (Type 0) G` the regular G-set has
exactly two endomorphisms (an equivariant self-map is right multiplication by the image of 1).
An equivalence is fully faithful, so its image Y in `Type 0` would satisfy
Nat.card (Y → Y) = 2, which is impossible: it is 0 for infinite Y and n ^ n for finite Y with
n elements, and n ^ n is never 2.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422682.main) := by
  have key : ∀ Y : Type, Nat.card (Y → Y) ≠ 2 := by
    intro Y hY
    rcases finite_or_infinite Y with hfin | hinf
    · rw [Nat.card_fun] at hY
      obtain ⟨n, hn⟩ : ∃ n, Nat.card Y = n := ⟨_, rfl⟩
      rw [hn] at hY
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · interval_cases n <;> simp at hY
      · have h3 : n ^ 2 ≤ n ^ n := Nat.pow_le_pow_right (by omega) h2
        nlinarith
    · have : Infinite (Y → Y) := Infinite.of_injective _ Function.const_injective
      rw [Nat.card_eq_zero_of_infinite] at hY
      exact absurd hY (by norm_num)
  intro h
  obtain ⟨e⟩ := h (Multiplicative (ZMod 2))
  have hG : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have eA : (Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ⟶
      Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ≃
      Multiplicative (ZMod 2) :=
    { toFun := fun f => f.hom (1 : Multiplicative (ZMod 2))
      invFun := fun g =>
        Action.Hom.mk (TypeCat.ofHom fun x : Multiplicative (ZMod 2) => x * g) (by
          intro k
          ext x
          exact mul_assoc k x g)
      left_inv := by
        intro f
        apply Action.Hom.ext
        ext (x : Multiplicative (ZMod 2))
        have hc : f.hom (x * 1) =
            x * (show Multiplicative (ZMod 2) from f.hom (1 : Multiplicative (ZMod 2))) :=
          types_congr_hom (f.comm x) (1 : Multiplicative (ZMod 2))
        have h0 : f.hom x = f.hom (x * 1) := congrArg _ (mul_one x).symm
        exact (h0.trans hc).symm
      right_inv := by
        intro g
        exact one_mul g }
  have h1 := Nat.card_congr ((e.fullyFaithfulFunctor.homEquiv
    (X := Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
    (Y := Action.ofMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).trans
    TypeCat.homEquiv)
  rw [Nat.card_congr eA, hG] at h1
  exact key _ h1.symm
