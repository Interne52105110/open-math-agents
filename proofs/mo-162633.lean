import OMAStatements.S_mo_162633
import Mathlib

/-!
Counterexample: a thin category X on four objects m, m', a, b with m, m' below a and b, and
p = i = the identity functor. In the arrow category (m ≤ m) is a product of (m ≤ a) and (m ≤ b),
but its image m under the codomain functor is not a product of a and b, since m' maps to a and b
but not to m.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro h
  have htrans : ∀ x y z : Fin 4, (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val)) →
      (y = z ∨ (y.val < 2 ∧ 2 ≤ z.val)) → (x = z ∨ (x.val < 2 ∧ 2 ≤ z.val)) := by decide
  have key : ∀ x y : Fin 4, (x = 0 ∨ (x.val < 2 ∧ 2 ≤ (0 : Fin 4).val)) →
      (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val)) →
      (y = 2 ∨ (y.val < 2 ∧ 2 ≤ (2 : Fin 4).val)) →
      (y = 3 ∨ (y.val < 2 ∧ 2 ≤ (3 : Fin 4).val)) →
      (y = 0 ∨ (y.val < 2 ∧ 2 ≤ (0 : Fin 4).val)) := by decide
  let inst : SmallCategory (Fin 4) :=
    { Hom := fun x y => PLift (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val))
      id := fun _ => ⟨Or.inl rfl⟩
      comp := fun f g => ⟨htrans _ _ _ f.down g.down⟩
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  have thin : ∀ {x y : Fin 4} (f g : PLift (x = y ∨ (x.val < 2 ∧ 2 ≤ y.val))), f = g :=
    fun _ _ => Subsingleton.elim _ _
  have thinC : ∀ {X Y : Comma (𝟭 (Fin 4)) (𝟭 (Fin 4))} (f g : X ⟶ Y), f = g :=
    fun f g => Comma.hom_ext f g (thin _ _) (thin _ _)
  have hP := @h (Fin 4) (Fin 4) (Fin 4) inst inst inst (𝟭 (Fin 4)) (𝟭 (Fin 4))
    inferInstance inferInstance inferInstance
  have hP2 : PreservesLimitsOfShape (Discrete WalkingPair)
      (Comma.snd (𝟭 (Fin 4)) (𝟭 (Fin 4))) := hP.preservesFiniteLimits _
  let e02 : (0 : Fin 4) ⟶ 2 := ⟨Or.inr ⟨by decide, by decide⟩⟩
  let e03 : (0 : Fin 4) ⟶ 3 := ⟨Or.inr ⟨by decide, by decide⟩⟩
  let e12 : (1 : Fin 4) ⟶ 2 := ⟨Or.inr ⟨by decide, by decide⟩⟩
  let e13 : (1 : Fin 4) ⟶ 3 := ⟨Or.inr ⟨by decide, by decide⟩⟩
  let A : Comma (𝟭 (Fin 4)) (𝟭 (Fin 4)) := ⟨0, 2, e02⟩
  let B : Comma (𝟭 (Fin 4)) (𝟭 (Fin 4)) := ⟨0, 3, e03⟩
  let P : Comma (𝟭 (Fin 4)) (𝟭 (Fin 4)) := ⟨0, 0, 𝟙 (0 : Fin 4)⟩
  let fst : P ⟶ A := { left := 𝟙 (0 : Fin 4), right := e02, w := thin _ _ }
  let snd : P ⟶ B := { left := 𝟙 (0 : Fin 4), right := e03, w := thin _ _ }
  have hlim : IsLimit (BinaryFan.mk fst snd) :=
    BinaryFan.IsLimit.mk _
      (fun {T} f g =>
        { left := f.left
          right := (⟨key T.left T.right f.left.down T.hom.down f.right.down
            g.right.down⟩ : T.right ⟶ (0 : Fin 4))
          w := thin _ _ })
      (fun _ _ => thinC _ _) (fun _ _ => thinC _ _) (fun _ _ _ _ _ => thinC _ _)
  have hlim' := (isLimitMapConeBinaryFanEquiv (Comma.snd (𝟭 (Fin 4)) (𝟭 (Fin 4))) fst snd)
    (isLimitOfPreserves (Comma.snd (𝟭 (Fin 4)) (𝟭 (Fin 4))) hlim)
  have l := (BinaryFan.IsLimit.lift' hlim' e12 e13).1
  have l2 : (1 : Fin 4) = 0 ∨ ((1 : Fin 4).val < 2 ∧ 2 ≤ (0 : Fin 4).val) := l.down
  revert l2
  decide
