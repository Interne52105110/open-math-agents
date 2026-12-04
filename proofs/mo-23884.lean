import OMAStatements.S_mo_23884
import Mathlib

/-!
`D x` is the infimum of `F y` over the `y` reachable from `x`. If `y` is reachable from `x`,
everything reachable from `y` is reachable from `x`, so `D x ≤ D y`; and `x` is reachable from
itself, so `D x ≤ F x`. If `G` is monotone, constant along `W` and below `F`, then `G x ≤ G y`
for every `y` reachable from `x` (an ordinary step uses monotonicity, a reversed weak
equivalence uses the invariance), hence `G x ≤ G y ≤ F y` and `G x ≤ D x`.
-/

open OMA.S_mo_23884 in
theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F _ R D
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    show sInf {z | ∃ y', Relation.ReflTransGen (Step W) x y' ∧ z = F y'} ≤
      sInf {z | ∃ y', Relation.ReflTransGen (Step W) y y' ∧ z = F y'}
    refine sInf_le_sInf ?_
    rintro z ⟨y', hy', rfl⟩
    exact ⟨y', Relation.ReflTransGen.trans hxy hy', rfl⟩
  · intro x
    show sInf {z | ∃ y', Relation.ReflTransGen (Step W) x y' ∧ z = F y'} ≤ F x
    exact sInf_le ⟨x, Relation.ReflTransGen.refl, rfl⟩
  · intro G hG hW hGF x
    show G x ≤ sInf {z | ∃ y', Relation.ReflTransGen (Step W) x y' ∧ z = F y'}
    have key : ∀ y, Relation.ReflTransGen (Step W) x y → G x ≤ G y := by
      intro y hy
      induction hy with
      | refl => exact le_rfl
      | tail _ hbc ih =>
        rcases hbc with hle | hw
        · exact ih.trans (hG hle)
        · exact ih.trans (hW _ _ hw).ge
    refine le_sInf ?_
    rintro z ⟨y, hy, rfl⟩
    exact (key y hy).trans (hGF y)
