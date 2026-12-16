import OMAStatements.S_mo_459341
import Mathlib

/-!
The two unipotents have different fixed lines. A simultaneous intertwiner
has equal diagonal entries and is upper triangular, forcing equal parameters.
The characteristic polynomial then identifies the two possible characters.
-/

open OMA.S_mo_459341 in
theorem OMA.solution : type_of% @OMA.S_mo_459341.main := by
  have facts (K : FieldData) :
      (∀ (lam : K.Carrier), lam ≠ K.zero →
      IsSL2 (hypergeomLS K lam).M0.mat ∧
      IsSL2 (hypergeomLS K lam).M1.mat ∧
      IsSL2 (hypergeomLS K lam).Minf.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
      IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat) ∧
      (∀ (lam mu : K.Carrier), lam ≠ K.zero → mu ≠ K.zero →
      SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu)) ∧
      (∀ (lam mu : K.Carrier),
      GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu) ∧
      (∀ (χ t : K.Carrier), χ ≠ K.zero →
      CharPolyEval K (hypergeomLS K (katzParam K χ)).Minf.mat t =
      K.mul (K.sub t χ) (K.sub t (K.inv χ))) ∧
      (∀ (χ₁ χ₂ : K.Carrier), χ₁ ≠ K.zero → χ₂ ≠ K.zero →
      (GlobalIso (hypergeomLS K (katzParam K χ₁)) (hypergeomLS K (katzParam K χ₂)) ↔
      χ₁ = χ₂ ∨ χ₁ = K.inv χ₂)) ∧
      (∀ (X Y : Mat2 K),
      DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
      DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K) := by
    let _ : Zero K.Carrier := ⟨K.zero⟩
    let _ : One K.Carrier := ⟨K.one⟩
    let _ : Add K.Carrier := ⟨K.add⟩
    let _ : Neg K.Carrier := ⟨K.neg⟩
    let _ : Mul K.Carrier := ⟨K.mul⟩
    let _ : CommRing K.Carrier := CommRing.ofMinimalAxioms K.add_assoc K.zero_add
      (fun a => (K.add_comm _ _).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul K.left_distrib
    have mulZ (x y : K.Carrier) (h : x * y = 0) : x = 0 ∨ y = 0 := by
      by_cases hx : x = 0
      · exact Or.inl hx
      right
      have hi : x * K.inv x = 1 := K.mul_inv_cancel x hx
      linear_combination K.inv x * h - y * hi
    have ha : K.add = (· + ·) := rfl
    have hm : K.mul = (· * ·) := rfl
    have hn : K.neg = (- ·) := rfl
    have hz : K.zero = 0 := rfl
    have ho : K.one = 1 := rfl
    have U (l : K.Carrier) : (hypergeomLS K l).M0.mat = ⟨1,1,0,1⟩ := rfl
    have V (l : K.Carrier) : (hypergeomLS K l).M1.mat = ⟨1,0,l,1⟩ := rfl
    have W (l : K.Carrier) : (hypergeomLS K l).Minf.mat = ⟨1,-1,-l,1+l⟩ := rfl
    have assoc (A B C : Mat2 K) : (A.mul B).mul C = A.mul (B.mul C) := by
      simp only [Mat2.mul, ha, hm, Mat2.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have rid (A : Mat2 K) : A.mul (Mat2.id K) = A := by
      cases A
      simp [Mat2.mul, Mat2.id, ha, hm, ho, hz]
    have lid (A : Mat2 K) : (Mat2.id K).mul A = A := by
      cases A
      simp [Mat2.mul, Mat2.id, ha, hm, ho, hz]
    let I : GL2 K := ⟨Mat2.id K, Mat2.id K, rid _, rid _⟩
    have self (A : Mat2 K) : (I.mat.mul A).mul I.inv = A := by
      change ((Mat2.id K).mul A).mul (Mat2.id K) = A
      rw [lid, rid]
    have iso (l m : K.Carrier) :
        GlobalIso (hypergeomLS K l) (hypergeomLS K m) ↔ l = m := by
      constructor
      · rintro ⟨P, h, g⟩
        have inter (A B : Mat2 K) (e : (P.mat.mul A).mul P.inv = B) :
            P.mat.mul A = B.mul P.mat := by
          rw [← e, assoc (P.mat.mul A), P.inv_mul, rid]
        have u := inter _ _ h
        have v := inter _ _ g
        have z := congrArg Mat2.d P.mul_inv
        simp [U, V, Mat2.mul, Mat2.id, ha, hm, hz, ho] at u v z
        have hc : P.mat.c = 0 := u.1
        have hd : P.mat.a = P.mat.d := by linear_combination u.2.1
        have nz : P.mat.d ≠ 0 := by
          intro e
          apply K.zero_ne_one
          change (0 : K.Carrier) = 1
          simpa [hc, e] using z
        exact sub_eq_zero.mp ((mulZ P.mat.d (l - m) (by
          rw [hd] at v
          linear_combination v.2.1)).resolve_left nz)
      · rintro rfl
        exact ⟨I, self _, self _⟩
    refine ⟨?_, ?_, iso, ?_, ?_, ?_⟩
    · intro l hl
      have ne : (1 : K.Carrier) ≠ 0 := Ne.symm K.zero_ne_one
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [IsSL2, U, Mat2.det, FieldData.sub, ha, hm, hn, ho]
      · simp [IsSL2, V, Mat2.det, FieldData.sub, ha, hm, hn, ho]
      · simp [IsSL2, W, Mat2.det, FieldData.sub, ha, hm, hn, ho]
      · simp [IsUnipotent2, U, Mat2.id, Mat2.sub, Mat2.add, Mat2.neg, Mat2.mul,
          Mat2.zero, ha, hm, hn, ho, hz, ne]
      · change l ≠ 0 at hl
        simp [IsUnipotent2, V, Mat2.id, Mat2.sub, Mat2.add, Mat2.neg, Mat2.mul,
          Mat2.zero, ha, hm, hn, ho, hz, hl]
      · rintro ⟨x, y, a, b, h, h1, h2, _, h4⟩
        simp [U, V, ha, hm] at h1 h2 h4
        have yy : y * y = 0 := by linear_combination y * h1 - x * h2
        have ey := (mulZ _ _ yy).elim id id
        rw [ey, add_zero, mul_zero] at h4
        exact h.elim (fun e => e ((mulZ _ _ h4).resolve_left hl)) (fun e => e ey)
    · intro l m hl hmu
      have il : l * K.inv l = 1 := K.mul_inv_cancel l hl
      have im : m * K.inv m = 1 := K.mul_inv_cancel m hmu
      have il' := (mul_comm _ _).trans il
      have im' := (mul_comm _ _).trans im
      let P : GL2 K := ⟨⟨l,0,0,m⟩, ⟨K.inv l,0,0,K.inv m⟩,
        by simp [Mat2.mul, Mat2.id, ha, hm, hz, ho, il, im],
        by simp [Mat2.mul, Mat2.id, ha, hm, hz, ho, il', im']⟩
      refine ⟨⟨I, self _⟩, ⟨P, ?_⟩⟩
      simp [P, V, Mat2.mul, ha, hm, mul_assoc, il, im]
    · intro x t hx
      have e : x * K.inv x = 1 := K.mul_inv_cancel x hx
      simp only [W, CharPolyEval, Mat2.tr, Mat2.det, katzParam, FieldData.sub, ha, hm, hn, ho]
      linear_combination -e
    · intro x y hx hy
      have ex : x * K.inv x = 1 := K.mul_inv_cancel x hx
      have ey : y * K.inv y = 1 := K.mul_inv_cancel y hy
      rw [iso]
      simp only [katzParam, FieldData.sub, ha, add_right_cancel_iff]
      constructor
      · intro e
        have p : (x - y) * (x - K.inv y) = 0 := by
          linear_combination x * e - ex + ey
        exact (mulZ _ _ p).imp sub_eq_zero.mp sub_eq_zero.mp
      · rintro (rfl | e)
        · rfl
        · nth_rw 1 [e] at ex
          have a : K.inv x = y := by linear_combination y * ex - K.inv x * ey
          rw [a, e, add_comm]
    · intro X Y
      simp only [DualMat2.mul, congK1Embed, DualMat2.id, lid, rid]
      simp [Mat2.add, Mat2.neg, Mat2.zero, ha, hn, hz, add_comm]
  refine ⟨fun K => (facts K).1, fun K => (facts K).2.1, fun K => (facts K).2.2.1,
    fun K => (facts K).2.2.2.1, fun K => (facts K).2.2.2.2.1,
    fun K => (facts K).2.2.2.2.2, ?_, ?_⟩
  · rintro K ⟨l,m,hl,hm,ne⟩ _ _ f r hf hr
    exact ⟨f (hypergeomLS K l), f (hypergeomLS K m),
      fun e => ne (((facts K).2.2.1 l m).mp (hf _ _ e)), hr _ _ ((facts K).2.1 l m hl hm)⟩
  · let x := katzParam F7 ⟨2, by decide⟩
    let y := katzParam F7 ⟨3, by decide⟩
    have hx : x ≠ F7.zero := by change (4 : Fin 7) ≠ 0; decide
    have hy : y ≠ F7.zero := by change (6 : Fin 7) ≠ 0; decide
    have ne : x ≠ y := by change (4 : Fin 7) ≠ 6; decide
    exact ⟨((facts F7).1 x hx).2.2.2.2.2, ((facts F7).1 y hy).2.2.2.2.2,
      (facts F7).2.1 x y hx hy, fun e => ne (((facts F7).2.2.1 x y).mp e)⟩
