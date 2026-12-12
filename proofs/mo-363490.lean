import OMAStatements.S_mo_363490
import Mathlib

/-!
Restrict the form to the two diagonal blocks and one mixed block.
Alternation recovers the other mixed block by skew symmetry.
Assemble the inverse using projections and the flipped mixed form.
-/

open OMA.S_mo_363490 in
theorem OMA.solution : type_of% @OMA.S_mo_363490.main := by
  intro R _ V _ _ U _ _ H p q
  let i := LinearMap.inl R V U
  let j := LinearMap.inr R V U
  let a := LinearMap.fst R V U
  let b := LinearMap.snd R V U
  let e : altBilin R (V × U) ≃ₗ[R]
      altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U := {
    toFun := fun w => (⟨w.val.compl₁₂ i i, fun x => w.property (i x)⟩,
      w.val.compl₁₂ i j, ⟨w.val.compl₁₂ j j, fun x => w.property (j x)⟩)
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
    invFun := fun t => ⟨t.1.val.compl₁₂ a a + t.2.1.compl₁₂ a b -
      t.2.1.flip.compl₁₂ b a + t.2.2.val.compl₁₂ b b, by
        intro x
        change t.1.val (a x) (a x) + t.2.1 (a x) (b x) - t.2.1 (a x) (b x) +
          t.2.2.val (b x) (b x) = 0
        rw [t.1.property (a x), t.2.2.property (b x), add_sub_cancel_right, add_zero]⟩
    left_inv := by
      intro w
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change w.val (i (a x)) (i (a y)) + w.val (i (a x)) (j (b y)) -
        w.val (i (a y)) (j (b x)) + w.val (j (b x)) (j (b y)) = w.val x y
      have split (z : V × U) : i (a z) + j (b z) = z := by simp [i, j, a, b]
      have h := w.property (i (a y) + j (b x))
      rw [map_add w.val, LinearMap.add_apply, map_add, map_add, w.property (i (a y)),
        w.property (j (b x)), zero_add, add_zero] at h
      calc
        _ = w.val (i (a x) + j (b x)) (i (a y) + j (b y)) := by
          rw [map_add w.val, LinearMap.add_apply, map_add, map_add]
          linear_combination -h
        _ = _ := by rw [split, split]
    right_inv := by
      rintro ⟨u, t, v⟩
      ext <;> simp [a, b, i, j] }
  refine ⟨e, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro h w
  ext x y
  · change w.val (p h x, q h 0) (p h y, q h 0) = w.val (p h x, 0) (p h y, 0)
    rw [map_zero]
  · change w.val (p h x, q h 0) (p h 0, q h y) = w.val (p h x, 0) (0, q h y)
    rw [map_zero, map_zero]
  · change w.val (p h 0, q h x) (p h 0, q h y) = w.val (0, q h x) (0, q h y)
    rw [map_zero]
