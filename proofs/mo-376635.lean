import OMAStatements.S_mo_376635
import Mathlib

/-!
Use finite sums for matrix composition and expand the quadratic form.
The triangular squares force every coordinate to vanish at equality.
In the abelian image the first two relations give a = b + c and b = 2c.
-/

open OMA.S_mo_376635 in
theorem OMA.solution : type_of% @OMA.S_mo_376635.main := by
  have sum {n : ℕ} (f : Fin n → ℤ) : intFinSum f = ∑ i, f i := by
    induction n with
    | zero => simp [intFinSum]
    | succ n ih =>
      rw [intFinSum, Fin.sum_univ_castSucc, ih]
      rfl
  have act (M N : Fin 8 → Fin 8 → ℤ) (v : Fin 8 → ℤ) :
      matVec M (matVec N v) = matVec (matMul M N) v := by
    funext i
    simp only [matVec, matMul, sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have ident (v : Fin 8 → ℤ) : matVec (matId 8) v = v := by
    funext i
    simp [matVec, sum, matId, ← Fin.ext_iff]
  have left : matMul e8Inv e8Mat = matId 8 := by
    funext i j
    exact (show ∀ i j, matMul e8Inv e8Mat i j = matId 8 i j by decide +kernel) i j
  have right : matMul e8Mat e8Inv = matId 8 := by
    funext i j
    exact (show ∀ i j, matMul e8Mat e8Inv i j = matId 8 i j by decide +kernel) i j
  refine ⟨⟨?_, right, left, ?_, ?_, ?_⟩, ?_, ?_⟩
  · funext i j
    exact (show ∀ i j, matTranspose e8Mat i j = e8Mat i j by decide +kernel) i j
  · intro w
    exact ⟨matVec e8Inv w, by rw [act, right, ident]⟩
  · intro x y he
    have h := congrArg (matVec e8Inv) he
    rwa [act, act, left, ident, ident] at h
  · have h : matMul (matTranspose e8SignDiag) e8Mat =
        fun i j => e8SignDiag i i * e8Mat i j := by
      funext i j
      exact (show ∀ i j, matMul (matTranspose e8SignDiag) e8Mat i j =
        e8SignDiag i i * e8Mat i j by decide +kernel) i j
    rw [h]
    funext i j
    exact (show ∀ i j, matMul (fun a b => e8SignDiag a a * e8Mat a b) e8SignDiag i j =
      e8MatPlus i j by decide +kernel) i j
  · have even (v : Fin 8 → ℤ) : ∃ k, quadForm e8Mat v = 2 * k := by
      refine ⟨v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5 + v 6 * v 6 + v 7 * v 7 -
        (v 0*v 1 + v 1*v 2 + v 2*v 3 + v 3*v 4 + v 4*v 5 + v 5*v 6 + v 4*v 7), ?_⟩
      simp [quadForm, matVec, intFinSum, e8Mat, e8Adj]
      ring
    have sos (v : Fin 8 → ℤ) : 840 * quadForm e8Mat v = e8ScaledSOS v := by
      simp [quadForm, matVec, intFinSum, e8Mat, e8Adj, e8ScaledSOS]
      ring
    have pos (v : Fin 8 → ℤ) : 0 ≤ quadForm e8Mat v ∧
        (quadForm e8Mat v = 0 → v = fun _ => 0) := by
      have h := sos v
      change 840 * quadForm e8Mat v =
        420 * (2*v 0-v 1) * (2*v 0-v 1) +
        140 * (3*v 1-2*v 2) * (3*v 1-2*v 2) +
        70 * (4*v 2-3*v 3) * (4*v 2-3*v 3) +
        42 * (5*v 3-4*v 4) * (5*v 3-4*v 4) +
        28 * (6*v 4-5*v 5-5*v 7) * (6*v 4-5*v 5-5*v 7) +
        20 * (7*v 5-6*v 6-5*v 7) * (7*v 5-6*v 6-5*v 7) +
        15 * (8*v 6-5*v 7) * (8*v 6-5*v 7) +
        105 * (v 7) * (v 7) at h
      have p0 := mul_self_nonneg (2*v 0-v 1)
      have p1 := mul_self_nonneg (3*v 1-2*v 2)
      have p2 := mul_self_nonneg (4*v 2-3*v 3)
      have p3 := mul_self_nonneg (5*v 3-4*v 4)
      have p4 := mul_self_nonneg (6*v 4-5*v 5-5*v 7)
      have p5 := mul_self_nonneg (7*v 5-6*v 6-5*v 7)
      have p6 := mul_self_nonneg (8*v 6-5*v 7)
      have p7 := mul_self_nonneg (v 7)
      constructor
      · linarith
      intro hz
      have z7 : (v 7) = 0 := mul_self_eq_zero.mp (by linarith)
      have z6 : (8*v 6-5*v 7) = 0 := mul_self_eq_zero.mp (by linarith)
      have z5 : (7*v 5-6*v 6-5*v 7) = 0 := mul_self_eq_zero.mp (by linarith)
      have z4 : (6*v 4-5*v 5-5*v 7) = 0 := mul_self_eq_zero.mp (by linarith)
      have z3 : (5*v 3-4*v 4) = 0 := mul_self_eq_zero.mp (by linarith)
      have z2 : (4*v 2-3*v 3) = 0 := mul_self_eq_zero.mp (by linarith)
      have z1 : (3*v 1-2*v 2) = 0 := mul_self_eq_zero.mp (by linarith)
      have z0 : (2*v 0-v 1) = 0 := mul_self_eq_zero.mp (by linarith)
      funext i
      fin_cases i <;> dsimp <;> omega
    have iffZero (v : Fin 8 → ℤ) : quadForm e8Mat v = 0 ↔ v = fun _ => 0 := by
      refine ⟨(pos v).2, ?_⟩
      rintro rfl
      simp [quadForm, sum]
    refine ⟨even, sos, fun v => (pos v).1, iffZero, ?_, ?_, by decide⟩
    · intro v hv
      have hp := (pos v).1
      have hn := mt (iffZero v).mp hv
      obtain ⟨k, hk⟩ := even v
      omega
    · rintro ⟨P, hP⟩
      have he := congrFun (congrFun hP 0) 0
      have hv : quadForm e8Mat (fun i => P i 0) = 1 := by
        change matMul (matMul (matTranspose P) e8Mat) P 0 0 = 1 at he
        rw [← he]
        simp only [quadForm, matVec, matMul, matTranspose, sum, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      obtain ⟨k, hk⟩ := even (fun i => P i 0)
      omega
  · constructor
    · intro A G a b c h
      let _ : Zero A := ⟨G.one⟩
      let _ : Add A := ⟨G.mul⟩
      let _ : Neg A := ⟨G.inv⟩
      let _ : AddCommGroup A := {
        add := G.mul
        zero := G.one
        neg := G.inv
        add_assoc := G.mul_assoc
        add_comm := G.mul_comm
        zero_add := G.one_mul
        add_zero := G.mul_one
        neg_add_cancel := G.mul_left_inv
        nsmul := nsmulRec
        zsmul := zsmulRec }
      obtain ⟨ha, hb, hc⟩ := h
      change 0 + a + a = a + b + c at ha
      change 0 + b + b + b = a + b + c at hb
      change 0 + c + c + c + c + c = a + b + c at hc
      change a = 0 ∧ b = 0 ∧ c = 0
      rw [zero_add, add_assoc a b c] at ha
      have ea := add_left_cancel ha
      rw [ea, zero_add] at hb hc
      have eb : b = c + c := by
        refine add_left_cancel (show b + b + b = b + b + (c + c) from ?_)
        exact hb.trans (by abel)
      rw [eb] at hc
      have ec : c = 0 := by
        refine add_left_cancel (show c+c+c+c+c+c = c+c+c+c+c+0 from ?_)
        exact (show c+c+c+c+c+c = c+c+c+(c+c)+c by abel).trans (hc.symm.trans (add_zero _).symm)
      simp [ea, eb, ec]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · exact fun h => (by decide : a5GenA 0 ≠ 0) (congrFun h 0)
      · exact fun h => (by decide : a5GenB 0 ≠ 0) (congrFun h 0)
      · exact fun h => (by decide : a5GenC 0 ≠ 0) (congrFun h 0)
