import OMAStatements.S_mo_325948
import Mathlib

/-!
Write `h y z = g y (C z)`. The two compatibility identities, read for the same function
`g y (C z)`, give `h (E x y) z + h (E x z) y = h (D x y) z + g y (D x (C z))`, and torsion freeness
makes `A = E - D` symmetric. The first formula is then the usual cyclic combination of three such
identities. For the second formula, `E = D + A` and `br x y = D x y - D y x` turn the curvature of
`E` into the curvature of `D` plus the displayed correction term, as an identity in `V`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E hsym hsa h3 h4 h5 h6 A
  have hA : ∀ a b, A a b = E a b - D a b := fun a b => rfl
  have hI : ∀ x y z,
      g (E x y) (C z) + g (E x z) (C y) = g (D x y) (C z) + g y (D x (C z)) := by
    intro x y z
    have a := h6 x y z
    have b := h5 x y (C z)
    have c := hsym y (C (E x z))
    have d := hsa (E x z) y
    linear_combination b - a - c - d
  have hT : ∀ x y z,
      g (E x y) (C z) - g (D x y) (C z) = g (E y x) (C z) - g (D y x) (C z) := by
    intro x y z
    have e0 : E x y - E y x = D x y - D y x := (h4 x y).trans (h3 x y).symm
    have e : E x y - D x y = E y x - D y x :=
      sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp e0).trans (add_comm _ _))
    have e' := congrArg (fun v => g v (C z)) e
    simp only [map_sub, AddMonoidHom.sub_apply] at e'
    exact e'
  refine ⟨?_, ?_⟩
  · intro x y z
    have e1 := hsa (E x y) z
    have e2 := hsa (D x y) z
    have e3 := hsa (D y x) z
    have e4 := hsa (D z x) y
    have s1 := hsym (D x (C y)) z
    have s2 := hsym (D y (C x)) z
    have s3 := hsym (D z (C x)) y
    have I1 := hI x z y
    have I2 := hI y z x
    have I3 := hI z y x
    have T1 := hT x y z
    have T2 := hT x z y
    have T3 := hT y z x
    simp only [OMA.S_mo_325948.endDeriv, hA, map_sub, AddMonoidHom.sub_apply]
    linear_combination 2 * e1 - e2 - s1 - s2 + e3 + s3 - e4 + I1 + I2 - I3 + T1 - T2 - T3
  · intro x y z w
    simp only [OMA.S_mo_325948.curvature, hA]
    rw [← h3 x y]
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
    ring
