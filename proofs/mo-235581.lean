import OMAStatements.S_mo_235581
import Mathlib

/-!
Use the Gram determinant identity for the wedge. The sums and differences of complementary coordinates give two unit vectors, inverted by taking half sums.
-/

open OMA.S_mo_235581 in
theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  constructor
  · intro u v hu hv huv
    constructor
    · simp [wedge]
      ring
    · simp [wedge]
      linear_combination
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hu + hv -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * huv
  · let f : GrPlus22 → S2 × S2 := fun a =>
      let p := a.val
      have hp := a.property.1
      have hn := a.property.2
      (⟨(p 0 + p 5, p 1 - p 4, p 2 + p 3), by
        dsimp
        linear_combination hn + 2 * hp⟩,
       ⟨(p 0 - p 5, p 1 + p 4, p 2 - p 3), by
        dsimp
        linear_combination hn - 2 * hp⟩)
    let g : S2 × S2 → GrPlus22 := fun a =>
      let x := a.1.val
      let y := a.2.val
      have hx := a.1.property
      have hy := a.2.property
      ⟨![(x.1 + y.1)/2, (x.2.1 + y.2.1)/2, (x.2.2 + y.2.2)/2,
          (x.2.2 - y.2.2)/2, (y.2.1 - x.2.1)/2, (x.1 - y.1)/2], by
        constructor
        · simp
          dsimp [x, y]
          linear_combination hx / 4 - hy / 4
        · simp
          dsimp [x, y]
          linear_combination hx / 2 + hy / 2⟩
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · rintro ⟨p, hp⟩
      apply Subtype.ext
      funext i
      fin_cases i <;> norm_num [f, g] <;> ring!
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      apply Prod.ext <;> apply Subtype.ext <;> refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (x.1 + y.1)/2 + (x.1 - y.1)/2 = x.1
        ring
      · change (x.2.1 + y.2.1)/2 - (y.2.1 - x.2.1)/2 = x.2.1
        ring
      · change (x.2.2 + y.2.2)/2 + (x.2.2 - y.2.2)/2 = x.2.2
        ring
      · change (x.1 + y.1)/2 - (x.1 - y.1)/2 = y.1
        ring
      · change (x.2.1 + y.2.1)/2 + (y.2.1 - x.2.1)/2 = y.2.1
        ring
      · change (x.2.2 + y.2.2)/2 - (x.2.2 - y.2.2)/2 = y.2.2
        ring
