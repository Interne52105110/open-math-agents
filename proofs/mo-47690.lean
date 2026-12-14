import OMAStatements.S_mo_47690
import Mathlib

/-!
Convert the recursive sums to finite sums. Reflection adds the weight at k
to the kth entry, so symmetry gives the quadratic correction. Splitting
the doubled sum into two blocks exposes the two cross terms.
-/

open OMA.S_mo_47690 in
theorem OMA.solution : type_of% @OMA.S_mo_47690.main := by
  have sf (n : ℕ) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl
  have symm {n : ℕ} (Q : LoopFreeQuiver n) (i j : Fin n) :
      cartanMatrix Q i j = cartanMatrix Q j i := by
    simp only [cartanMatrix, Q.adj_symm i j, eq_comm (a := i) (b := j)]
  have trans {n : ℕ} (M : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) :
      dot (matVec M x) y = dot x (matVec (langlandsDual M) y) := by
    simp only [dot, matVec, sf, Finset.sum_mul, Finset.mul_sum, langlandsDual]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cm {n : ℕ} (Q : LoopFreeQuiver n) (v : Fin n → ℤ) (i : Fin n) :
      matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
    have e (j : Fin n) : cartanMatrix Q i j * v j =
        (if i = j then 2 * v j else 0) - adjInt Q i j * v j := by
      by_cases h : i = j
      · subst j
        simp [cartanMatrix, adjInt, Q.adj_diag]
      · simp [cartanMatrix, adjInt, h]
    simp only [matVec, sf, e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨?_, fun _ Q => ⟨fun i j => symm Q j i, trans _⟩, ?_, ?_⟩
  · intro n Q v w
    refine ⟨?_, ?_, ?_⟩
    · simp only [repSpaceDim, gaugeGroupDim, nakajimaDim, quadForm, dot, sf, cm,
        mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (2 : ℤ), ← Finset.mul_sum]
      ring
    · simp only [nakajimaDim, quadForm, dot, sf, nakajimaWeight, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    intro k
    let a := nakajimaWeight Q v w k
    let u := reflectDimVec Q k v w
    let C := cartanMatrix Q
    have hu (i : Fin n) : u i = v i + if k = i then a else 0 := by
      by_cases h : k = i
      · subst i
        simp only [u, reflectDimVec, if_true, a, nakajimaWeight, cm]
        ring
      · simp [u, reflectDimVec, h, Ne.symm h]
    have shift (x : Fin n → ℤ) : dot x u = dot x v + x k * a := by
      simp [dot, sf, hu, mul_add, mul_ite, Finset.sum_add_distrib]
    have mv (i : Fin n) : matVec C u i = matVec C v i + C i k * a := shift (C i)
    constructor
    · intro i
      change w i - matVec C u i = w i - matVec C v i - a * C i k
      rw [mv]
      ring
    · have comm (x y : Fin n → ℤ) : dot x y = dot y x := by
        simp only [dot, mul_comm]
      have ht : langlandsDual C = C := funext fun i => funext fun j => symm Q j i
      have h := trans C u v
      rw [ht, comm u, shift] at h
      have diag : C k k = 2 := if_pos rfl
      change 2 * dot u w - dot u (matVec C u) = 2 * dot v w - dot v (matVec C v)
      rw [comm u w, shift, comm w v, comm u, shift, h, mv, diag, comm (matVec C v)]
      dsimp only [a, nakajimaWeight, C]
      ring
  · intro n Q
    let D := doubledCopyQuiver Q
    have ll (i j : Fin n) : cartanMatrix D (Fin.castAdd n i) (Fin.castAdd n j) = cartanMatrix Q i j := by
      simp [D, cartanMatrix, doubledCopyQuiver]
    have rr (i j : Fin n) : cartanMatrix D (Fin.natAdd n i) (Fin.natAdd n j) = cartanMatrix Q i j := by
      simp [D, cartanMatrix, doubledCopyQuiver]
    have lr (i j : Fin n) : cartanMatrix D (Fin.castAdd n i) (Fin.natAdd n j) = if i = j then -1 else 0 := by
      have h : Fin.castAdd n i ≠ Fin.natAdd n j := by
        intro e
        have he := congrArg Fin.val e
        change i.val = n + j.val at he
        omega
      rw [cartanMatrix, if_neg h]
      simp [D, doubledCopyQuiver, Fin.ext_iff]
      split <;> rfl
    have rl (i j : Fin n) : cartanMatrix D (Fin.natAdd n i) (Fin.castAdd n j) = if i = j then -1 else 0 := by
      rw [symm, lr]
      by_cases h : i = j
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    constructor
    · have sl (i : Fin n) : swapIdx (Fin.castAdd n i) = Fin.natAdd n i := by
        apply Fin.ext
        simp [swapIdx, add_comm]
      have sr (i : Fin n) : swapIdx (Fin.natAdd n i) = Fin.castAdd n i := by
        apply Fin.ext
        simp [swapIdx]
      intro i j
      change cartanMatrix D (swapIdx i) (swapIdx j) = cartanMatrix D i j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [sl, sr, ll, rr, lr, rl]
    · intro v w
      have jl (i : Fin n) : joinVec v w (Fin.castAdd n i) = v i := by simp [joinVec]
      have jr (i : Fin n) : joinVec v w (Fin.natAdd n i) = w i := by simp [joinVec]
      have ml (i : Fin n) : matVec (cartanMatrix D) (joinVec v w) (Fin.castAdd n i) =
          matVec (cartanMatrix Q) v i - w i := by
        unfold matVec
        rw [sf, Fin.sum_univ_add, sf]
        simp only [ll, lr, jl, jr, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        ring
      have mr (i : Fin n) : matVec (cartanMatrix D) (joinVec v w) (Fin.natAdd n i) =
          matVec (cartanMatrix Q) w i - v i := by
        unfold matVec
        rw [sf, Fin.sum_univ_add, sf]
        simp only [rr, rl, jl, jr, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        ring
      change quadForm (cartanMatrix D) (joinVec v w) = _
      unfold nakajimaDim quadForm dot
      rw [sf, Fin.sum_univ_add]
      simp only [sf, ml, mr, jl, jr, mul_sub, Finset.sum_sub_distrib,
        show ∀ i, w i * v i = v i * w i from fun i => mul_comm _ _]
      ring
  · refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
    rintro x ⟨i, hi⟩
    change 0 < (0 + x 0 * (0 + 2 * x 0 + -1 * x 1) + x 1 * (0 + -1 * x 0 + 2 * x 1))
    fin_cases i
    · nlinarith [sq_pos_of_ne_zero (show x 0 ≠ 0 from hi), sq_nonneg (x 1),
        sq_nonneg (x 0 - x 1)]
    · nlinarith [sq_pos_of_ne_zero (show x 1 ≠ 0 from hi), sq_nonneg (x 0),
        sq_nonneg (x 0 - x 1)]
