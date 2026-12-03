import OMAStatements.S_mo_457964
import Mathlib

/-!
The Fourier coordinate of `f` at `e` is simply `f * e`, because `f` is the sum of its monomials.
The map `f ↦ (f * e i)_i` lands in the blocks since each `e i` is idempotent. Its inverse is the
sum of the components: `∑ i, f * e i = f * ∑ i, e i = f`, and for a family `v` of block elements
`(∑ i, v i) * e j = v j` because `v i = v i * e i` and `e i * e j = 0` for `i ≠ j`. Compatibility
with products uses that each `e i` is central and idempotent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hc hid _ horth hsum
  have hfc : ∀ f a : MonoidAlgebra k G, OMA.S_mo_457964.fourierCoordinate f a = f * a := by
    intro f a
    exact (Finsupp.sum_mul a f.coeff (f := MonoidAlgebra.single)).symm.trans
      (congrArg (· * a) (MonoidAlgebra.sum_coeff_single f))
  refine ⟨
    { toFun := fun f i => ⟨OMA.S_mo_457964.fourierCoordinate f (e i), by
          rw [hfc, mul_assoc, hid]⟩
      invFun := fun v => ∑ i, (v i).val
      left_inv := fun f => by
        show ∑ i, OMA.S_mo_457964.fourierCoordinate f (e i) = f
        simp only [hfc]
        rw [← Finset.mul_sum, hsum, mul_one]
      right_inv := fun v => by
        funext j
        apply Subtype.ext
        show OMA.S_mo_457964.fourierCoordinate (∑ i, (v i).val) (e j) = (v j).val
        rw [hfc, Finset.sum_mul, Finset.sum_eq_single j]
        · exact (v j).property
        · intro i _ hij
          have h := (v i).property
          rw [← h, mul_assoc, horth i j hij, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ j) h },
    fun f i => rfl, fun v => rfl, ?_⟩
  intro f g i
  show OMA.S_mo_457964.fourierCoordinate (f * g) (e i) =
    OMA.S_mo_457964.fourierCoordinate f (e i) * OMA.S_mo_457964.fourierCoordinate g (e i)
  have h1 : e i * (g * e i) = g * e i := by
    rw [← mul_assoc, hc i g, mul_assoc, hid]
  rw [hfc, hfc, hfc, mul_assoc f (e i), h1, mul_assoc]
