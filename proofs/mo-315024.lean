import OMAStatements.S_mo_315024
import Mathlib

/-!
Multiplication of blocks separates the integer form matrices from the
ordered coefficient products. Check the form identities entrywise, then
pair the two orders of each distinct pair to obtain the commutators.
The weighted traces separate in the same way.
-/

open OMA.S_mo_315024 in
theorem OMA.solution : type_of% @OMA.S_mo_315024.main := by
  have bm {R : Type} [Ring R] (A B : FormMatrix) (a b : R) :
      block A a * block B b = block (A * B) (a * b) := by
    ext i j
    simp only [block, Matrix.mul_apply, Finset.sum_smul, smul_mul_assoc,
      mul_smul_comm, mul_smul]
    exact Finset.sum_congr rfl fun x _ => smul_comm (B x j) (A i x) (a*b)
  have ba {R : Type} [Ring R] (A : FormMatrix) (a b : R) :
      block A (a+b) = block A a + block A b := by
    ext i j
    simp [block, smul_add]
  have hg : ∀ (i : Fin 3) (r s : Fin 8),
      (hodge * wedge i * hodge) r s = (parity * contract i) r s ∧
      (hodge * contract i * hodge) r s = (wedge i * parity) r s ∧
      (hodge * wedge i * hodge) r s = (-1 : ℤ) ^ (degree s - 1) * contract i r s := by
    decide +kernel
  have hs (i : Fin 3) : hodge * wedge i * hodge = parity * contract i :=
    Matrix.ext fun r s => (hg i r s).1
  refine ⟨fun i => ⟨hs i, Matrix.ext fun r s => (hg i r s).2.1,
    fun r s => (hg i r s).2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro R _ d g D S
    have e : D = exteriorD (fun i => d i + g i) := by
      simp only [D, exteriorD, ba, Finset.sum_add_distrib]
    refine ⟨e, ?_⟩
    rw [e]
    simp only [S, exteriorD, Finset.mul_sum, Finset.sum_mul, bm, one_mul, mul_one, hs]
  · intro R _ d D S J
    have hc : ∀ (i j : Fin 3) (r s : Fin 8),
        (wedge i * hodge * middleSign * hodge * wedge j * middleSign) r s =
          -(wedge i * wedge j * parity) r s ∧
        (hodge * wedge i * middleSign * wedge j * hodge * middleSign) r s =
          -(contract i * contract j * parity) r s ∧
        (wedge i * wedge j * parity) r s = -(wedge j * wedge i * parity) r s ∧
        (contract i * contract j * parity) r s = -(contract j * contract i * parity) r s := by
      decide +kernel
    have hw (i j : Fin 3) : wedge i * hodge * middleSign * hodge * wedge j * middleSign =
        -(wedge i * wedge j * parity) := Matrix.ext fun r s => (hc i j r s).1
    have ht (i j : Fin 3) : hodge * wedge i * middleSign * wedge j * hodge * middleSign =
        -(contract i * contract j * parity) := Matrix.ext fun r s => (hc i j r s).2.1
    have bn (A : FormMatrix) (a : R) : block (-A) a = -block A a := by
      ext i j
      simp [block]
    have bz (a : R) : block (0 : FormMatrix) a = 0 := by
      ext i j
      simp [block]
    have bs (A : FormMatrix) (a b : R) : block A (a-b) = block A a - block A b := by
      ext i j
      simp [block, smul_sub]
    have collect (op : Fin 3 → FormMatrix)
        (h : ∀ i j r s, (op i * op j * parity) r s = -(op j * op i * parity) r s) :
        (∑ i, ∑ j, block (-(op i * op j * parity)) (d i * d j)) = -curvature op d := by
      have z (i) : op i * op i * parity = 0 := by
        ext r s
        rw [Matrix.zero_apply]
        have := h i i r s
        omega
      have a (i j) : op i * op j * parity = -(op j * op i * parity) :=
        Matrix.ext fun r s => h i j r s
      simp only [Fin.sum_univ_three, curvature, OMA.S_mo_315024.commutator, z, a 1 0, a 2 0, a 2 1,
        bn, bz, bs]
      abel
    constructor
    · simp only [D, S, J, exteriorD, Finset.sum_mul, bm, mul_one]
      simp only [Finset.mul_sum, Finset.sum_mul, bm, mul_one, hw]
      exact collect wedge fun i j r s => (hc i j r s).2.2.1
    · have se : S * D = ∑ i, S * block (wedge i) (d i) := by
        unfold D exteriorD
        rw [Finset.mul_sum]
      rw [se]
      simp only [D, exteriorD, S, J, Finset.sum_mul, bm, one_mul, mul_one]
      simp only [Finset.mul_sum, Finset.sum_mul, bm, mul_one, ht]
      exact collect contract fun i j r s => (hc i j r s).2.2.2
  · intro K _ n i j k a b S J V X
    let tr (w : Fin 8 → ℤ) (A : FormMatrix) := ∑ s, w s * A s s
    have tf (w : Fin 8 → ℤ) (A : FormMatrix) (c : Matrix (Fin n) (Fin n) K) :
        weightedTrace w (block A c) = tr w A • Matrix.trace c := by
      simp only [weightedTrace, block, tr, Matrix.trace_smul, Finset.sum_smul, mul_smul]
    have ta (w : Fin 8 → ℤ) (A B : Matrix (Fin 8) (Fin 8) (Matrix (Fin n) (Fin n) K)) :
        weightedTrace w (A+B) = weightedTrace w A + weightedTrace w B := by
      simp [weightedTrace, smul_add, Finset.sum_add_distrib]
    have check : ∀ i j k : Fin 3,
        tr oddWeight (wedge i * hodge * middleSign * xTerm j k) =
          tr evenWeight (hodge * wedge i * middleSign * xTerm j k) ∧
        tr (fun _ => 1) (hodge * wedge i * middleSign * xTerm j k) = 2 * epsilon i j k := by
      unfold tr
      decide +kernel
    have tot (A : FormMatrix) : tr (fun _ => 1) A = tr oddWeight A + tr evenWeight A := by
      unfold tr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      unfold evenWeight
      ring
    simp only [S, J, V, X, add_mul, bm, one_mul, mul_one, ta, tf]
    refine ⟨by rw [(check i j k).1], ?_, by rw [(check i j k).2]⟩
    rw [(check i j k).1, tot, add_smul]
  · intro K L _ _ _ n e a b
    unfold adjointMatrix
    rw [LinearMap.trace_eq_matrix_trace K e, LinearMap.toMatrix_comp e e e]
