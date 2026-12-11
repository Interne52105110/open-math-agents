import OMAStatements.S_mo_370969
import Mathlib

/-!
Raising row i to the power p ^ (n - 1 - i) (an injective operation, Frobenius being additive)
turns the system into the linear system M y = c over L, where M is the image in L of the matrix
of the statement and y j = x j ^ (p ^ (n - 1)). The map x ↦ y is a bijection of L ^ n since L is
algebraically closed of characteristic p. A square linear system over a field has exactly one
solution if and only if its determinant is nonzero, and the determinant of M is the image of the
determinant computed in K.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p _ K _ _ L _ _ _ n a b
  have hAC : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hcL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hinj : ∀ (e : ℕ) (s t : L), s ^ p ^ e = t ^ p ^ e → s = t :=
    fun e s t h => (iterateFrobenius L p e).injective h
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) L, M = (algebraMap K L).mapMatrix
      (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))) := ⟨_, rfl⟩
  have hMij : ∀ i j : Fin n, M i j = algebraMap K L (a i j) ^ p ^ (n - 1 - (i : ℕ)) := by
    intro i j
    rw [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow]
  have hdet : M.det =
      algebraMap K L (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))).det := by
    rw [hM, ← RingHom.map_det]
  have hK : (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))).det ≠ 0 ↔ M.det ≠ 0 := by
    rw [hdet]
    exact (map_ne_zero (algebraMap K L)).symm
  have hrow : ∀ (x : Fin n → L) (i : Fin n),
      (M *ᵥ fun j => x j ^ p ^ (n - 1)) i =
        (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) ^ p ^ (n - 1 - (i : ℕ)) := by
    intro x i
    have he : p ^ (i : ℕ) * p ^ (n - 1 - (i : ℕ)) = p ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [sum_pow_char_pow]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMij, mul_pow, ← pow_mul, he]
  have heq : ∀ x : Fin n → L,
      (∀ i : Fin n, ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
      (M *ᵥ fun j => x j ^ p ^ (n - 1)) =
        fun i : Fin n => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ)) := by
    intro x
    constructor
    · intro h
      funext i
      rw [hrow, h]
    · intro h i
      have h' := congrFun h i
      rw [hrow] at h'
      exact hinj _ _ _ h'
  refine Iff.trans ?_ hK.symm
  constructor
  · rintro ⟨x, hx, huniq⟩ hdet0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    choose w hw using fun j : Fin n =>
      IsAlgClosed.exists_pow_nat_eq (x j ^ p ^ (n - 1) + v j) (pow_pos hp (n - 1))
    have hw' : (fun j => w j ^ p ^ (n - 1)) = (fun j => x j ^ p ^ (n - 1)) + v := funext hw
    have hsol : ∀ i : Fin n,
        ∑ j, algebraMap K L (a i j) * w j ^ p ^ (i : ℕ) = algebraMap K L (b i) :=
      (heq w).mpr (by rw [hw', Matrix.mulVec_add, hMv, add_zero]; exact (heq x).mp hx)
    have hwx : w = x := huniq w hsol
    apply hv0
    funext j
    have h1 := hw j
    rw [hwx] at h1
    exact left_eq_add.mp h1
  · intro hdL
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdL
    choose x0 hx0 using fun j : Fin n =>
      IsAlgClosed.exists_pow_nat_eq
        ((M⁻¹ *ᵥ fun i : Fin n => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ))) j)
        (pow_pos hp (n - 1))
    have hx0' : (fun j => x0 j ^ p ^ (n - 1)) =
        M⁻¹ *ᵥ fun i : Fin n => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ)) := funext hx0
    have hsol : ∀ i : Fin n,
        ∑ j, algebraMap K L (a i j) * x0 j ^ p ^ (i : ℕ) = algebraMap K L (b i) :=
      (heq x0).mpr (by
        rw [hx0', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec])
    refine ⟨x0, hsol, ?_⟩
    intro x' hx'
    have h1 := (heq x').mp hx'
    have h2 := (heq x0).mp hsol
    have h3 := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr hu) (h1.trans h2.symm)
    funext j
    exact hinj _ _ _ (congrFun h3 j)
