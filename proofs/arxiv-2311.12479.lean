import OMAStatements.S_arxiv_2311_12479
import Mathlib

/-!
Rewrite the recursive sums as finite sums. Homogeneity lets a parity sign
pass through a product, and the Cartan entries cancel in paired positions.
-/

open OMA.S_arxiv_2311_12479 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479.main := by
  have fs : ∀ {n} (f : Fin n → ℤ), sumFin f = ∑ i, f i := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ n ih => intro f; rw [sumFin, ih, Fin.sum_univ_succ]
  have mm {n} (A B : SMat n) : matMul A B = Matrix.of A * Matrix.of B := by
    funext i j
    exact fs _
  have ass {n} (A B C : SMat n) :
      matMul (matMul A B) C = matMul A (matMul B C) := by
    rw [mm (matMul A B), mm A (matMul B C), mm, mm]
    exact Matrix.mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C)
  have tr {n} (A B : SMat n) :
      matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
    funext i j
    simp [matTrans, matMul, fs, mul_comm]
  have l {n} (A B C : SMat n) (c : ℤ) :
      matMul (matAdd A (matScale c B)) C =
      matAdd (matMul A C) (matScale c (matMul B C)) := by
    funext i j
    simp [matMul, fs, matAdd, matScale, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have r {n} (A B C : SMat n) (c : ℤ) :
      matMul A (matAdd B (matScale c C)) =
      matAdd (matMul A B) (matScale c (matMul A C)) := by
    funext i j
    simp [matMul, fs, matAdd, matScale, mul_add, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N p q t A B C
    constructor
    · funext i j
      cases p <;> cases q <;> simp [superBracket, matScale, matAdd, superSign]
      ring
    · funext i j
      simp only [superBracket, l, r, ass, matAdd, matScale, matZero]
      cases p <;> cases q <;> cases t <;> simp [superSign] <;> ring
  · intro n m p q X Y hx hy
    let J := ospForm n m
    let d := ospParity n m
    have hom (a b) (A B : SMat (ospDim n m)) (ha : IsHomog n m a A)
        (hb : IsHomog n m b B) : IsHomog n m (xor a b) (matMul A B) := by
      intro i j h
      rw [matMul, fs]
      apply Finset.sum_eq_zero
      intro k _
      by_cases e : xor (d i) (d k) = a
      · have f : xor (d k) (d j) ≠ b := by
          intro f
          apply h
          rw [← e, ← f]
          change xor (d i) (d j) = _
          cases d i <;> cases d k <;> cases d j <;> rfl
        rw [hb k j f, mul_zero]
      · rw [ha i k e, zero_mul]
    have entry (A B : SMat (ospDim n m)) (i j) :
        matMul A B i j = ∑ k, A i k * B k j := fs _
    have prod (a b) (A B : SMat (ospDim n m)) (ha : IsOsp n m a A)
        (hb : IsOsp n m b B) (i j) :
        matMul (matTrans (matMul A B)) J i j =
          superSign a b * superSign (xor a b) (d i) * matMul J (matMul B A) i j := by
      have step : matMul (matTrans B) (matMul (matTrans A) J) i j =
          -superSign a b * superSign a (d i) * matMul (matTrans B) (matMul J A) i j := by
        conv_lhs => rw [entry]
        conv_rhs => rhs; rw [entry]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        change B k i * matMul (matTrans A) J k j = _ * (B k i * _)
        by_cases e : xor (d k) (d i) = b
        · have u : matMul (matTrans A) J k j = -(superSign a (d k) * matMul J A k j) :=
            eq_neg_of_add_eq_zero_left (ha.2 k j)
          rw [u, ← e]
          cases a <;> cases d i <;> cases d k <;> simp [superSign]
        · rw [hb.1 k i e]; ring
      rw [tr, ass, step, ← ass, ← ass J]
      have v : matMul (matMul (matTrans B) J) A i j =
          -superSign b (d i) * matMul (matMul J B) A i j := by
        conv_lhs => rw [entry]
        conv_rhs => rhs; rw [entry]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have u : matMul (matTrans B) J i k = -(superSign b (d i) * matMul J B i k) :=
          eq_neg_of_add_eq_zero_left (hb.2 i k)
        rw [u]; ring
      rw [v]
      cases a <;> cases b <;> cases d i <;> simp [superSign]
    constructor
    · intro i j h
      have h' : xor (d i) (d j) ≠ xor q p := by rw [Bool.xor_comm q]; exact h
      simp [superBracket, matAdd, matScale, hom p q X Y hx.1 hy.1 i j h,
        hom q p Y X hy.1 hx.1 i j h']
    · intro i j
      have t : matTrans (superBracket p q X Y) =
          matAdd (matTrans (matMul X Y)) (matScale (-superSign p q) (matTrans (matMul Y X))) := rfl
      change matMul _ J i j + superSign _ (d i) * matMul J _ i j = 0
      rw [t, superBracket, l, r]
      simp only [matAdd, matScale, prod p q X Y hx hy, prod q p Y X hy hx]
      cases p <;> cases q <;> cases d i <;> simp [superSign] <;> ring
  · intro n m h h' d d'
    have diag (u : Fin n → ℤ) (v : Fin m → ℤ) (i j) :
        ospCartan n m u v i j = if i = j then ospCartan n m u v i i else 0 := by
      by_cases e : i = j
      · simp [e]
      · simp [ospCartan, e]
    constructor
    · constructor
      · intro i j e
        rw [diag]
        split
        · subst j; simp at e
        · rfl
      · intro i j
        have left : matMul (matTrans (ospCartan n m h d)) (ospForm n m) i j =
            ospCartan n m h d i i * ospForm n m i j := by
          rw [matMul, fs, Finset.sum_eq_single i]
          · rfl
          · intro k _ hk; simp [matTrans, ospCartan, hk]
          · simp
        have right : matMul (ospForm n m) (ospCartan n m h d) i j =
            ospForm n m i j * ospCartan n m h d j j := by
          rw [matMul, fs, Finset.sum_eq_single j]
          · intro k _ hk; simp [ospCartan, hk]
          · simp
        rw [left, right]
        simp only [superSign, Bool.false_and, Bool.false_eq_true, if_false, one_mul]
        by_cases z : ospForm n m i j = 0
        · simp [z]
        have opp : ospCartan n m h d i i = -ospCartan n m h d j j := by
          have hi := i.isLt
          have hj := j.isLt
          unfold ospDim at hi hj
          unfold ospForm at z
          split_ifs at z <;> try contradiction
          · simp only [ospCartan, if_true]
            split_ifs <;> try omega
            · rw [neg_neg]
              exact congrArg h (Fin.ext (by simp only; omega))
            · exact congrArg Neg.neg (congrArg h (Fin.ext (by simp only; omega)))
          · simp only [ospCartan, if_true]
            rw [dif_neg (show ¬i.val < n by omega), dif_neg (show i.val ≠ n by omega),
              dif_neg (show ¬i.val < 2*n+1 by omega), dif_pos (show i.val < 2*n+1+m by omega),
              dif_neg (show ¬j.val < n by omega), dif_neg (show j.val ≠ n by omega),
              dif_neg (show ¬j.val < 2*n+1 by omega), dif_neg (show ¬j.val < 2*n+1+m by omega),
              neg_neg]
            exact congrArg d (Fin.ext (by simp only; omega))
          · simp only [ospCartan, if_true]
            rw [dif_neg (show ¬i.val < n by omega), dif_neg (show i.val ≠ n by omega),
              dif_neg (show ¬i.val < 2*n+1 by omega), dif_neg (show ¬i.val < 2*n+1+m by omega),
              dif_neg (show ¬j.val < n by omega), dif_neg (show j.val ≠ n by omega),
              dif_neg (show ¬j.val < 2*n+1 by omega), dif_pos (show j.val < 2*n+1+m by omega)]
            exact congrArg Neg.neg (congrArg d (Fin.ext (by simp only; omega)))
        rw [opp]; ring
    · have comm (u v u' v') (i j) :
          matMul (ospCartan n m u v) (ospCartan n m u' v') i j =
          if i = j then ospCartan n m u v i i * ospCartan n m u' v' i i else 0 := by
        rw [matMul, fs, Finset.sum_eq_single i]
        · rw [diag u' v' i j, mul_ite, mul_zero]
        · intro k _ hk; rw [diag u v i k, if_neg (Ne.symm hk), zero_mul]
        · simp
      funext i j
      simp [superBracket, matAdd, matScale, matZero, superSign, comm, mul_comm]
      split <;> simp
  · intro n m a c
    simp [ospPairing, oddRoot, fs]
  · intro n m α w h
    have e : ospPairing n m (wAdd w α) α = ospPairing n m w α := by
      simp only [ospPairing, fs, wAdd, add_mul, Finset.sum_add_distrib] at h ⊢
      omega
    have neg (v) : ospPairing n m v (wNeg α) = -ospPairing n m v α := by
      simp [ospPairing, fs, wNeg, Finset.sum_neg_distrib]; ring
    by_cases hw : ospPairing n m w α = 0
    · simp [oddReflect, neg, hw]
    · simp [oddReflect, neg, hw, e]
      simp [wAdd, wNeg]
  · intro m c w
    dsimp only
    have e : ospPairing 1 m w (oddRoot 1 m 0 c) = -(w.1 0 + w.2 c) := by
      simp [ospPairing, fs, oddRoot, mul_ite]; ring
    refine ⟨e, ?_⟩
    change (oddReflect 1 m (oddRoot 1 m 0 c) w).1 0 + (oddReflect 1 m (oddRoot 1 m 0 c) w).2 c = w.1 0 + w.2 c ∧
      (w.1 0 + w.2 c = 0 ↔ oddReflect 1 m (oddRoot 1 m 0 c) w = w)
    by_cases hw : w.1 0 + w.2 c = 0
    · simp [oddReflect, e, hw]
    · have ne : wAdd w (oddRoot 1 m 0 c) ≠ w := by
        intro he
        have := congrArg (fun x : Weight 1 m => x.1 0) he
        simp [wAdd, oddRoot] at this
      simp only [oddReflect, e, neg_eq_zero, if_neg hw]
      refine ⟨?_, iff_of_false hw ne⟩
      simp only [wAdd, oddRoot, if_true]
      ring
