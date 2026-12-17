import OMAStatements.S_mo_282262
import Mathlib

/-!
Convert the recursive sums to finite sums and exchange summation order
to obtain matrix associativity. Transport differentials by conjugation.
If two adjacent ranks are positive, a single nonzero differential
distinguishes two complexes.
-/

open OMA.S_mo_282262 in
theorem OMA.solution : type_of% @OMA.S_mo_282262.main := by
  have sums (n : ℕ) (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      rw [finSum, Fin.sum_univ_castSucc, ih]
      rfl
  have assoc {m n p q : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ)
      (D : Fin p → Fin q → ℤ) :
      matMul (matMul A B) D = matMul A (matMul B D) := by
    funext i j
    simp only [matMul, sums, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have mv {m n p : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ)
      (v : Fin p → ℤ) : matVec A (matVec B v) = matVec (matMul A B) v := by
    funext i
    exact (congrFun (congrFun (assoc A B (fun j (_ : Fin 1) => v j)) i) 0).symm
  have left {m n : ℕ} (A : Fin m → Fin n → ℤ) : matMul (idMat m) A = A := by
    funext i j
    simp [matMul, idMat, sums, ← Fin.ext_iff]
  have right {m n : ℕ} (A : Fin m → Fin n → ℤ) : matMul A (idMat n) = A := by
    funext i j
    simp [matMul, idMat, sums, ← Fin.ext_iff]
  have comm {c : CritProfile} {C D : MorseComplex c} (f : ChainMap C D) (k : ℕ) :
      matMul (f.map k) (C.d k) = matMul (D.d k) (f.map (k+1)) :=
    funext fun i => funext (f.comm k i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c C D f g iso
    have bd (k : ℕ) (v : Fin (c k) → ℤ) (h : IsBoundary C k v) :
        IsBoundary D k (matVec (f.map k) v) := by
      obtain ⟨w,hw⟩ := h
      refine ⟨matVec (f.map (k+1)) w, ?_⟩
      rw [mv, ← comm, ← mv, funext hw]
      exact fun _ => rfl
    refine ⟨?_, bd, ?_, ?_, ?_⟩
    · rintro (_|k) v h
      · trivial
      · rw [IsCycle] at h ⊢
        rw [mv, ← comm, ← mv]
        have e : matVec (C.d k) v = 0 := funext h
        rw [e]
        simp [matVec, sums]
    · intro k v w h
      have hh := bd k _ h
      unfold Homologous
      have sub : matVec (f.map k) (fun i => v i - w i) =
          fun i => matVec (f.map k) v i - matVec (f.map k) w i := by
        funext i
        simp [matVec, sums, mul_sub, Finset.sum_sub_distrib]
      rw [← sub]
      exact hh
    · intro k v i
      rw [mv, show matMul (g.map k) (f.map k) = idMat _ from
        funext fun a => funext (iso.1 k a)]
      simp [matVec, sums, idMat, ← Fin.ext_iff]
    · intro k v i
      rw [mv, show matMul (f.map k) (g.map k) = idMat _ from
        funext fun a => funext (iso.2 k a)]
      simp [matVec, sums, idMat, ← Fin.ext_iff]
  · intro c C F
    have inv (k : ℕ) : matMul (F.inv k) (F.fwd k) = idMat _ :=
      funext fun i => funext (F.left_inv k i)
    have e (k : ℕ) : matMul (conjDiff C F k) (F.fwd (k+1)) =
        matMul (F.fwd k) (C.d k) := by
      rw [conjDiff, assoc, inv, right]
    have b (k : ℕ) : matMul (F.inv k) (conjDiff C F k) =
        matMul (C.d k) (F.inv (k+1)) := by
      rw [conjDiff, ← assoc, ← assoc, inv, left]
    let D : MorseComplex c := ⟨conjDiff C F, by
      intro k i j
      have z : matMul (C.d k) (C.d (k+1)) = 0 :=
        funext fun a => funext (C.d_sq_zero k a)
      rw [show conjDiff C F (k+1) = matMul (matMul (F.fwd (k+1)) (C.d (k+1))) (F.inv (k+2)) from rfl, ← assoc, ← assoc, e,
        assoc (F.fwd k) (C.d k) (C.d (k+1)), z]
      simp [matMul, sums]⟩
    exact ⟨D, fun _ _ _ => rfl,
      ⟨F.fwd, fun k i j => congrFun (congrFun (e k).symm i) j⟩,
      ⟨F.inv, fun k i j => congrFun (congrFun (b k) i) j⟩,
      F.left_inv, F.right_inv⟩
  · intro c
    constructor
    · intro h C D k i j
      have hi := i.isLt
      have hj := j.isLt
      rcases h k with hk | hk <;> omega
    · intro h k
      by_contra! hn
      let C (a : ℤ) : MorseComplex c := {
        d := fun l _ _ => if l = k then a else 0
        d_sq_zero := by
          intro l i j
          by_cases hl : l = k
          · simp [matMul, sums, show l+1 ≠ k by omega]
          · simp [matMul, sums, hl] }
      have he := h (C 0) (C 1) k ⟨0,by omega⟩ ⟨0,by omega⟩
      simp [C] at he
  · intro c C D f h k i j
    have e (l : ℕ) : f.map l = idMat _ := funext fun a => funext (h l a)
    have hh := comm f k
    rw [e, e, left, right] at hh
    exact congrFun (congrFun hh i) j
  · intro c C F h k i j
    unfold IsPerfect at h
    simp [conjDiff, matMul, sums, h]
