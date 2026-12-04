import OMAStatements.S_mo_344794
import Mathlib

/-!
On an ultrametric space, `dist x y < r` is an equivalence relation. Pick a representative `c x` of
the class of each point (via a quotient and `Quotient.out`) and set `g = f ∘ c`. Then `g` is constant
on classes, is within `L * r` of `f`, and is `L`-Lipschitz because points in different classes satisfy
`dist (c x) (c y) ≤ dist x y` by the ultrametric inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ hu L f hf r hr
  obtain ⟨c, hc1, hc2⟩ : ∃ c : X → X, (∀ x, dist (c x) x < r) ∧
      (∀ x y, dist x y < r → c x = c y) := by
    let s : Setoid X := ⟨fun x y => dist x y < r,
      ⟨fun x => by rw [dist_self]; exact hr, fun h => by rwa [dist_comm],
        fun h1 h2 => lt_of_le_of_lt (hu _ _ _) (max_lt h1 h2)⟩⟩
    refine ⟨fun x => (Quotient.mk s x).out, fun x => ?_, fun x y h => ?_⟩
    · exact Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s x))
    · exact congrArg Quotient.out (Quotient.sound (s := s) h)
  refine ⟨fun x => f (c x), LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun x y h => congrArg f (hc2 x y h), fun x => ?_⟩
  · show dist (f (c x)) (f (c y)) ≤ L * dist x y
    rcases lt_or_ge (dist x y) r with h | h
    · rw [hc2 x y h, dist_self]
      exact mul_nonneg L.coe_nonneg dist_nonneg
    · have h1 : dist (c x) (c y) ≤ dist x y := by
        refine (hu (c x) x (c y)).trans (max_le ((hc1 x).le.trans h)
          ((hu x y (c y)).trans (max_le le_rfl ?_)))
        rw [dist_comm]
        exact (hc1 y).le.trans h
      exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h1 L.coe_nonneg)
  · exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hc1 x).le L.coe_nonneg)
