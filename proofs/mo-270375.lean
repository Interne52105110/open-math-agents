import OMAStatements.S_mo_270375
import Mathlib

/-!
Composing with conjugation gives a linear map. Evaluate the inner product
on basis vectors for unitarity and skew symmetry, then take determinants.
-/

open Matrix in
open OMA.S_mo_270375 in
theorem OMA.solution : type_of% @OMA.S_mo_270375.main := by
  intro n g ha hs hi
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => g (star x)
      map_add' := by intro x y; rw [star_add, ha]
      map_smul' := by intro c x; simp [star_smul, hs] }
  let U := Matrix.toLin'.symm f
  have rep (v : Fin n → ℂ) : g v = U *ᵥ star v := by
    rw [← Matrix.toLin'_apply]
    change g v = Matrix.toLin' (Matrix.toLin'.symm f) (star v)
    rw [LinearEquiv.apply_symm_apply]
    change g v = g (star (star v))
    rw [star_star]
  let e : Fin n → Fin n → ℂ := fun i : Fin n => Pi.single i (1 : ℂ)
  have se (i : Fin n) : star (e i) = e i := by
    funext j
    by_cases h : j = i <;> simp [e, h]
  have ge (i : Fin n) : g (e i) = U.col i := by
    rw [rep, se, mulVec_single_one]
  have unit : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro i j
    have H := hi (e i) (e j)
    rw [ge, ge] at H
    change (∑ k, star (U k i) * U k j) = star (e j) ⬝ᵥ e i at H
    rw [se] at H
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [H]
    unfold e
    rw [single_dotProduct, one_mul, Pi.single_apply]
    simp only [eq_comm]
  have uniq (V : Matrix (Fin n) (Fin n) ℂ) (hv : ∀ v, g v = V *ᵥ star v) : V = U := by
    apply Matrix.mulVec_injective
    funext v
    simpa using (hv (star v)).symm.trans (rep (star v))
  refine ⟨⟨U, ⟨unit, mul_eq_one_comm.mp unit, rep⟩, fun V h => uniq V h.2.2⟩, ?_⟩
  intro h
  have skew (u v : Fin n → ℂ) : hermInner u (g v) = -hermInner v (g u) := by
    have H := hi (g v) u
    rw [h] at H
    rw [← H]
    simp [hermInner, Finset.sum_neg_distrib]
  have tr : Uᵀ = -U := by
    apply Matrix.ext
    intro i j
    have H := skew (e j) (e i)
    change star (e j) ⬝ᵥ g (e i) = -(star (e i) ⬝ᵥ g (e j)) at H
    rw [se, se, ge, ge] at H
    unfold e at H
    rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at H
    exact H
  have van {z : ℂ} (hz : z = -z) : z = 0 := by
    linear_combination hz / 2
  refine ⟨fun v => ?_, fun V hv => by rw [uniq V hv, tr], ?_⟩
  · exact van (skew v v)
  · by_contra hn
    have H := congrArg Matrix.det tr
    rw [det_transpose, det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.mp hn).neg_one_pow,
      neg_one_mul] at H
    exact (Matrix.det_ne_zero_of_left_inverse unit) (van H)
