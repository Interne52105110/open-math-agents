import OMAStatements.S_mo_77612
import Mathlib

/-!
Write D = d + s. Then D * D = 1 and D changes parity, so its odd/even blocks are mutually
inverse; this gives the first part. For two contractions, Φ = d s₁ + s₂ d preserves the degree,
satisfies (d + s₂) Φ = Φ (d + s₁), and Φ = 1 + (d s₁)(s₂ d) with (s₂ d)(d s₁) = 0, so each
parity block of Φ has determinant 1 (Sylvester). The gauge law comes from the block diagonal
determinant (block triangular determinant over the degrees). Continuity is that of det.
The explicit family uses matrix units: d = t E₀₁' + E₁₂, s = t⁻¹ E₁'₀ + E₂₁.
-/

open OMA.S_mo_77612 in
theorem OMA.solution : type_of% @OMA.S_mo_77612.main := by
  have H1 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ) (C : FramedComplex K r)
      (S : StrictContraction C) (p t : TotalIdx r), p.1.1 % 2 = t.1.1 % 2 →
      (C.d + S.s) p t = 0 := by
    intro K _ n r C S p t h
    rw [Matrix.add_apply, C.deg_d p t (by omega), S.deg_s p t (by omega), add_zero]
  have H2 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ) (c c' c'' : ℕ)
      (M P : Matrix (TotalIdx r) (TotalIdx r) K),
      (∀ p t : TotalIdx r, p.1.1 % 2 = c → t.1.1 % 2 ≠ c'' → M p t = 0) →
      (M * P).submatrix (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
        (Subtype.val : {q : TotalIdx r // q.1.1 % 2 = c'} → TotalIdx r) =
      M.submatrix (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
          (Subtype.val : {t : TotalIdx r // t.1.1 % 2 = c''} → TotalIdx r) *
        P.submatrix (Subtype.val : {t : TotalIdx r // t.1.1 % 2 = c''} → TotalIdx r)
          (Subtype.val : {q : TotalIdx r // q.1.1 % 2 = c'} → TotalIdx r) := by
    intro K _ n r c c' c'' M P hM
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun t : TotalIdx r => t.1.1 % 2 = c'')
      (fun j => M p.1 j * P j q.1)]
    have hz : ∑ t : {t : TotalIdx r // ¬ t.1.1 % 2 = c''}, M p.1 t.1 * P t.1 q.1 = 0 :=
      Finset.sum_eq_zero (fun t _ => by rw [hM p.1 t.1 p.2 t.2, zero_mul])
    rw [hz, add_zero]
  have H3 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ)
      (A B : Matrix (TotalIdx r) (TotalIdx r) K),
      (∀ p m : TotalIdx r, A p m ≠ 0 → p.1.1 % 2 ≠ m.1.1 % 2) →
      (∀ m t : TotalIdx r, B m t ≠ 0 → m.1.1 % 2 ≠ t.1.1 % 2) →
      ∀ p t : TotalIdx r, p.1.1 % 2 ≠ t.1.1 % 2 → (A * B) p t = 0 := by
    intro K _ n r A B hA hB p t hpt
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    by_cases h1 : A p m = 0
    · rw [h1, zero_mul]
    by_cases h2 : B m t = 0
    · rw [h2, mul_zero]
    have := hA p m h1
    have := hB m t h2
    omega
  have hdc : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ) (C : FramedComplex K r)
      (p m : TotalIdx r), C.d p m ≠ 0 → p.1.1 % 2 ≠ m.1.1 % 2 := by
    intro K _ n r C p m h hc
    exact h (C.deg_d p m (by omega))
  have hsc : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ) (C : FramedComplex K r)
      (S : StrictContraction C) (p m : TotalIdx r), S.s p m ≠ 0 → p.1.1 % 2 ≠ m.1.1 % 2 := by
    intro K _ n r C S p m h hc
    exact h (S.deg_s p m (by omega))
  have P1 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ)
      (C : FramedComplex K r) (S : StrictContraction C),
      evenToOdd C S * oddToEven C S = 1 ∧
      oddToEven C S * evenToOdd C S = 1 ∧
      Fintype.card (EvenIdx r) = Fintype.card (OddIdx r) ∧
      ∀ e : EvenIdx r ≃ OddIdx r, torsion e C S ≠ 0 := by
    intro K _ n r C S
    have hD : (C.d + S.s) * (C.d + S.s) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, C.d_sq, S.s_sq, zero_add, add_zero,
        S.homotopy]
    have hEO : evenToOdd C S * oddToEven C S = 1 := by
      have h := H2 K n r 1 1 0 (C.d + S.s) (C.d + S.s)
        (fun p t hp ht => H1 K n r C S p t (by omega))
      rw [hD, Matrix.submatrix_one _ Subtype.val_injective] at h
      exact h.symm
    have hOE : oddToEven C S * evenToOdd C S = 1 := by
      have h := H2 K n r 0 0 1 (C.d + S.s) (C.d + S.s)
        (fun p t hp ht => H1 K n r C S p t (by omega))
      rw [hD, Matrix.submatrix_one _ Subtype.val_injective] at h
      exact h.symm
    have hcard : Fintype.card (EvenIdx r) = Fintype.card (OddIdx r) := by
      have eqv : (OddIdx r → K) ≃ₗ[K] (EvenIdx r → K) :=
        LinearEquiv.ofLinearMap (Matrix.toLin' (oddToEven C S)) (Matrix.toLin' (evenToOdd C S))
          (by rw [← Matrix.toLin'_mul, hOE, Matrix.toLin'_one])
          (by rw [← Matrix.toLin'_mul, hEO, Matrix.toLin'_one])
      have := eqv.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
      exact this.symm
    refine ⟨hEO, hOE, hcard, ?_⟩
    intro e h0
    have hmul : (oddToEven C S).submatrix id e * (evenToOdd C S).submatrix e id = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, hOE, Matrix.submatrix_id_id]
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    unfold torsion at h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have P2 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ)
      (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r)
      (S₁ S₂ : StrictContraction C), torsion e C S₁ = torsion e C S₂ := by
    intro K _ n r e C S1 S2
    have hdsd : ∀ S : StrictContraction C, C.d * S.s * C.d = C.d := fun S => by
      have h1 : S.s * C.d = 1 - C.d * S.s := by rw [← S.homotopy]; abel
      rw [Matrix.mul_assoc, h1, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, C.d_sq,
        Matrix.zero_mul, sub_zero]
    have hcomm : (C.d + S2.s) * (C.d * S1.s + S2.s * C.d) =
        (C.d * S1.s + S2.s * C.d) * (C.d + S1.s) := by
      rw [← sub_eq_zero]
      have key : (C.d + S2.s) * (C.d * S1.s + S2.s * C.d) -
          (C.d * S1.s + S2.s * C.d) * (C.d + S1.s) =
          C.d * C.d * S1.s + C.d * S2.s * C.d + S2.s * S2.s * C.d - C.d * S1.s * C.d -
            C.d * (S1.s * S1.s) - S2.s * (C.d * C.d) := by noncomm_ring
      rw [key, C.d_sq, S2.s_sq, S1.s_sq, hdsd S2, hdsd S1]
      simp
    have hΦ1 : C.d * S1.s + S2.s * C.d = 1 + C.d * S1.s * (S2.s * C.d) := by
      rw [← sub_eq_zero]
      have key : C.d * S1.s + S2.s * C.d - (1 + C.d * S1.s * (S2.s * C.d)) =
          C.d * S1.s * (1 - (C.d * S2.s + S2.s * C.d)) + C.d * S1.s * C.d * S2.s - C.d * S2.s +
            (C.d * S2.s + S2.s * C.d - 1) := by noncomm_ring
      rw [key, S2.homotopy, hdsd S1]
      simp
    have hX : ∀ p t : TotalIdx r, p.1.1 % 2 ≠ t.1.1 % 2 → (C.d * S1.s) p t = 0 :=
      H3 K n r C.d S1.s (hdc K n r C) (hsc K n r C S1)
    have hY : ∀ p t : TotalIdx r, p.1.1 % 2 ≠ t.1.1 % 2 → (S2.s * C.d) p t = 0 :=
      H3 K n r S2.s C.d (hsc K n r C S2) (hdc K n r C)
    have hΦp : ∀ p t : TotalIdx r, p.1.1 % 2 ≠ t.1.1 % 2 →
        (C.d * S1.s + S2.s * C.d) p t = 0 := fun p t h => by
      rw [Matrix.add_apply, hX p t h, hY p t h, add_zero]
    have hdetΦ : ∀ c : ℕ, ((C.d * S1.s + S2.s * C.d).submatrix
        (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) Subtype.val).det = 1 := by
      intro c
      have hXY := H2 K n r c c c (C.d * S1.s) (S2.s * C.d) (fun p t hp ht => hX p t (by omega))
      have hYX := H2 K n r c c c (S2.s * C.d) (C.d * S1.s) (fun p t hp ht => hY p t (by omega))
      have h0 : S2.s * C.d * (C.d * S1.s) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.d, C.d_sq, Matrix.zero_mul, Matrix.mul_zero]
      have e1 : ((1 : Matrix (TotalIdx r) (TotalIdx r) K) + C.d * S1.s * (S2.s * C.d)).submatrix
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) =
          (1 : Matrix (TotalIdx r) (TotalIdx r) K).submatrix
            (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
            (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) +
            (C.d * S1.s * (S2.s * C.d)).submatrix
              (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
              (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) := rfl
      have e0 : (0 : Matrix (TotalIdx r) (TotalIdx r) K).submatrix
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) = 0 := rfl
      have hYX' : (S2.s * C.d).submatrix
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) *
          (C.d * S1.s).submatrix
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
          (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) = 0 := by
        exact hYX.symm.trans ((congrArg (fun M : Matrix (TotalIdx r) (TotalIdx r) K =>
          M.submatrix (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)
            (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r)) h0).trans e0)
      rw [hΦ1, e1, Matrix.submatrix_one _ Subtype.val_injective, hXY]
      exact (Matrix.det_one_add_mul_comm _ _).trans
        ((congrArg (fun M => (1 + M).det) hYX').trans (by simp))
    have hL := H2 K n r 0 1 1 (C.d + S2.s) (C.d * S1.s + S2.s * C.d)
      (fun p t hp ht => H1 K n r C S2 p t (by omega))
    have hR := H2 K n r 0 1 0 (C.d * S1.s + S2.s * C.d) (C.d + S1.s)
      (fun p t hp ht => hΦp p t (by omega))
    rw [hcomm] at hL
    have hEq := hL.symm.trans hR
    have hdet := congrArg Matrix.det
      (congrArg (fun M : Matrix (EvenIdx r) (OddIdx r) K => M.submatrix id e) hEq)
    rw [Matrix.submatrix_mul _ _ id e e e.bijective,
      Matrix.submatrix_mul _ _ id id e Function.bijective_id, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self e, Matrix.submatrix_id_id, hdetΦ 0, hdetΦ 1, mul_one,
      one_mul] at hdet
    unfold torsion
    exact hdet.symm
  have hGpres : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ)
      (h : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) (p t : TotalIdx r),
      p.1 ≠ t.1 → blockDiagMatrix h p t = 0 := fun _ _ _ _ _ _ _ hpt => dif_neg hpt
  have hbd : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ) (c : ℕ)
      (h : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K),
      ((blockDiagMatrix h).submatrix
        (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) Subtype.val).det =
      ∏ k : {k : Fin (n + 1) // k.1 % 2 = c}, (h k.1).det := by
    intro K _ n r c h
    have hbt : Matrix.BlockTriangular ((blockDiagMatrix h).submatrix
        (Subtype.val : {p : TotalIdx r // p.1.1 % 2 = c} → TotalIdx r) Subtype.val)
        (fun p => (⟨p.1.1, p.2⟩ : {k : Fin (n + 1) // k.1 % 2 = c})) := by
      intro i j hij
      exact hGpres K n r h i.1 j.1 (fun heq => hij.ne (Subtype.ext heq.symm))
    rw [hbt.det_fintype]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    obtain ⟨kk, hkk⟩ := k
    let φ : Fin (r kk) ≃ {a : {p : TotalIdx r // p.1.1 % 2 = c} //
        (⟨a.1.1, a.2⟩ : {k : Fin (n + 1) // k.1 % 2 = c}) = ⟨kk, hkk⟩} :=
      Equiv.ofBijective (fun j => ⟨⟨⟨kk, j⟩, hkk⟩, rfl⟩)
        ⟨fun j j' hjj => eq_of_heq (Sigma.mk.inj_iff.mp
          (show (⟨kk, j⟩ : TotalIdx r) = ⟨kk, j'⟩ from congrArg (fun x => x.1.1) hjj)).2,
         fun a => by
          obtain ⟨⟨⟨k', j⟩, hk'⟩, hb⟩ := a
          obtain rfl : k' = kk := congrArg Subtype.val hb
          exact ⟨j, rfl⟩⟩
    rw [← Matrix.det_submatrix_equiv_self φ]
    exact congrArg Matrix.det (Matrix.ext fun j j' => dif_pos rfl)
  have P3 : ∀ (K : Type) [Field K] (n : ℕ) (r : Fin (n + 1) → ℕ)
      (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r) (S : StrictContraction C)
      (g g_inv : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K),
      (∀ k : Fin (n + 1), g k * g_inv k = 1) →
      (∀ k : Fin (n + 1), g_inv k * g k = 1) →
      ∀ (C' : FramedComplex K r) (S' : StrictContraction C'),
        C'.d = blockDiagMatrix g * C.d * blockDiagMatrix g_inv →
        S'.s = blockDiagMatrix g * S.s * blockDiagMatrix g_inv →
        torsion e C' S' =
          (∏ k : EvenDeg n, (g k.1).det) * (∏ k : OddDeg n, (g k.1).det)⁻¹ *
            torsion e C S := by
    intro K _ n r e C S g g_inv hg _ C' S' hd hs
    have hsum : C'.d + S'.s = blockDiagMatrix g * ((C.d + S.s) * blockDiagMatrix g_inv) := by
      rw [hd, hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    have hG0 : ∀ p t : TotalIdx r, p.1.1 % 2 = 0 → t.1.1 % 2 ≠ 0 →
        blockDiagMatrix g p t = 0 :=
      fun p t hp ht => hGpres K n r g p t (fun h => ht (by rw [← h]; exact hp))
    have hD0 : ∀ p t : TotalIdx r, p.1.1 % 2 = 0 → t.1.1 % 2 ≠ 1 → (C.d + S.s) p t = 0 :=
      fun p t hp ht => H1 K n r C S p t (by omega)
    have e1 := H2 K n r 0 1 0 (blockDiagMatrix g) ((C.d + S.s) * blockDiagMatrix g_inv) hG0
    have e2 := H2 K n r 0 1 1 (C.d + S.s) (blockDiagMatrix g_inv) hD0
    have hO : oddToEven C' S' =
        ((blockDiagMatrix g).submatrix Subtype.val Subtype.val :
          Matrix (EvenIdx r) (EvenIdx r) K) *
        (oddToEven C S * ((blockDiagMatrix g_inv).submatrix Subtype.val Subtype.val :
          Matrix (OddIdx r) (OddIdx r) K)) := by
      have h0 : oddToEven C' S' = (C'.d + S'.s).submatrix Subtype.val Subtype.val := rfl
      rw [h0, hsum, e1, e2]
      rfl
    have hinvprod : (∏ k : {k : Fin (n + 1) // k.1 % 2 = 1}, (g_inv k.1).det) =
        (∏ k : OddDeg n, (g k.1).det)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      have h1 := congrArg Matrix.det (hg k.1)
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact eq_inv_of_mul_eq_one_right h1
    unfold torsion
    rw [hO, Matrix.submatrix_mul _ _ id id e Function.bijective_id,
      Matrix.submatrix_mul _ _ id e e e.bijective, Matrix.det_mul, Matrix.det_mul,
      Matrix.submatrix_id_id, Matrix.det_submatrix_equiv_self e, hbd K n r 0 g,
      hbd K n r 1 g_inv, hinvprod]
    ring
  have P4 : ∀ (X : Type) [TopologicalSpace X]
      (K : Type) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
      (n : ℕ) (r : Fin (n + 1) → ℕ) (e : EvenIdx r ≃ OddIdx r)
      (C : X → FramedComplex K r) (S : ∀ x : X, StrictContraction (C x)),
      (∀ p q : TotalIdx r, Continuous (fun x => (C x).d p q)) →
      (∀ p q : TotalIdx r, Continuous (fun x => (S x).s p q)) →
      Continuous (fun x => torsion e (C x) (S x)) ∧
      ∀ x : X, torsion e (C x) (S x) ≠ 0 := by
    intro X _ K _ _ _ n r e C S hd hs
    refine ⟨?_, fun x => (P1 K n r (C x) (S x)).2.2.2 e⟩
    show Continuous fun x => (Matrix.submatrix (oddToEven (C x) (S x)) id e).det
    exact Continuous.matrix_det
      (continuous_matrix fun i j => (hd i.1 (e j).1).add (hs i.1 (e j).1))
  refine ⟨P1, P2, P3, P4, ?_⟩
  intro K _
  dsimp only
  obtain ⟨i00, i10, i11, i20, cd, e, hall, hE, he, hinj, c00, c10, c11, c20, d00, d10, d11, d20,
      n1, n2, n3, n4, n5, n6⟩ :
    ∃ (i00 i10 i11 i20 : TotalIdx (![1, 2, 1] : Fin 3 → ℕ))
      (cd : TotalIdx (![1, 2, 1] : Fin 3 → ℕ) → ℕ)
      (e : EvenIdx (![1, 2, 1] : Fin 3 → ℕ) ≃ OddIdx (![1, 2, 1] : Fin 3 → ℕ)),
      (∀ p, p = i00 ∨ p = i10 ∨ p = i11 ∨ p = i20) ∧
      (∀ p : EvenIdx (![1, 2, 1] : Fin 3 → ℕ), p.1 = i00 ∨ p.1 = i20) ∧
      (∀ p : EvenIdx (![1, 2, 1] : Fin 3 → ℕ), (e p).1 = if p.1 = i00 then i11 else i10) ∧
      (∀ x y, cd x = cd y → x = y) ∧
      cd i00 = 0 ∧ cd i10 = 1 ∧ cd i11 = 2 ∧ cd i20 = 3 ∧
      i00.1.1 = 0 ∧ i10.1.1 = 1 ∧ i11.1.1 = 1 ∧ i20.1.1 = 2 ∧
      i00 ≠ i10 ∧ i00 ≠ i11 ∧ i00 ≠ i20 ∧ i10 ≠ i11 ∧ i10 ≠ i20 ∧ i11 ≠ i20 :=
    ⟨⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩,
      fun p => p.1.1 + p.2.1 + p.1.1 / 2,
      ⟨fun p => if p.1 = ⟨0, ⟨0, by decide⟩⟩ then ⟨⟨1, ⟨1, by decide⟩⟩, by decide⟩
          else ⟨⟨1, ⟨0, by decide⟩⟩, by decide⟩,
        fun q => if q.1 = ⟨1, ⟨1, by decide⟩⟩ then ⟨⟨0, ⟨0, by decide⟩⟩, by decide⟩
          else ⟨⟨2, ⟨0, by decide⟩⟩, by decide⟩,
        by intro x; revert x; decide, by intro x; revert x; decide⟩,
      by decide⟩
  have hcd : Function.Injective cd := by
    intro x y h
    exact hinj x y h
  have hz : ∀ (i j k l : TotalIdx (![1, 2, 1] : Fin 3 → ℕ)) (c c' : K), j ≠ k →
      Matrix.single i j c * Matrix.single k l c' = 0 := by
    intro i j k l c c' h
    simp [h]
  have hs1 : ∀ (i j l : TotalIdx (![1, 2, 1] : Fin 3 → ℕ)) (c c' : K),
      Matrix.single i j c * Matrix.single j l c' = Matrix.single i l (c * c') := by
    intro i j l c c'
    simp
  refine ⟨e, fun t => ⟨Matrix.single i00 i11 t.1 + Matrix.single i10 i20 1, ?_, ?_⟩,
    fun t => ⟨Matrix.single i11 i00 t.1⁻¹ + Matrix.single i20 i10 1, ?_, ?_, ?_⟩, ?_⟩
  · intro p q h
    rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.single_apply_of_ne, add_zero]
    · rintro ⟨rfl, rfl⟩
      omega
    · rintro ⟨rfl, rfl⟩
      omega
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hz i00 i11 i00 i11 _ _ n2.symm,
      hz i00 i11 i10 i20 _ _ n4.symm, hz i10 i20 i00 i11 _ _ n3.symm,
      hz i10 i20 i10 i20 _ _ n5.symm]
    simp only [add_zero]
  · intro p q h
    rw [Matrix.add_apply, Matrix.single_apply_of_ne, Matrix.single_apply_of_ne, add_zero]
    · rintro ⟨rfl, rfl⟩
      omega
    · rintro ⟨rfl, rfl⟩
      omega
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hz i11 i00 i11 i00 _ _ n2,
      hz i11 i00 i20 i10 _ _ n3, hz i20 i10 i11 i00 _ _ n4, hz i20 i10 i20 i10 _ _ n5]
    simp only [add_zero]
  · show (Matrix.single i00 i11 t.1 + Matrix.single i10 i20 1) *
        (Matrix.single i11 i00 t.1⁻¹ + Matrix.single i20 i10 1) +
        (Matrix.single i11 i00 t.1⁻¹ + Matrix.single i20 i10 1) *
        (Matrix.single i00 i11 t.1 + Matrix.single i10 i20 1) = 1
    simp only [Matrix.add_mul, Matrix.mul_add]
    rw [hs1 i00 i11 i00, hz i00 i11 i20 i10 _ _ n6, hz i10 i20 i11 i00 _ _ n6.symm,
      hs1 i10 i20 i10, hs1 i11 i00 i11, hz i11 i00 i10 i20 _ _ n1,
      hz i20 i10 i00 i11 _ _ n1.symm, hs1 i20 i10 i20, mul_inv_cancel₀ t.2,
      inv_mul_cancel₀ t.2, one_mul]
    simp only [add_zero, zero_add]
    ext p q
    rcases hall p with rfl | rfl | rfl | rfl <;>
      simp [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, ← hcd.eq_iff, c00, c10,
        c11, c20]
  · intro t
    have h00 : i00.1.1 % 2 = 0 := by omega
    have hM : ∀ M : Matrix (EvenIdx (![1, 2, 1] : Fin 3 → ℕ)) (OddIdx (![1, 2, 1] : Fin 3 → ℕ)) K,
        (∀ p q, M p q = ((Matrix.single i00 i11 t.1 + Matrix.single i10 i20 1 +
          (Matrix.single i11 i00 t.1⁻¹ + Matrix.single i20 i10 1) :
            Matrix (TotalIdx (![1, 2, 1] : Fin 3 → ℕ)) (TotalIdx (![1, 2, 1] : Fin 3 → ℕ)) K))
            p.1 q.1) →
        (M.submatrix id e).det = t.1 := by
      intro M hMpq
      have hdiag : M.submatrix id e = Matrix.diagonal
          (fun p : EvenIdx (![1, 2, 1] : Fin 3 → ℕ) => if p.1 = i00 then t.1 else 1) := by
        ext p q
        rw [Matrix.submatrix_apply, hMpq]
        rcases hE p with hp | hp <;> rcases hE q with hq | hq <;>
          simp [Matrix.diagonal_apply, Matrix.add_apply, he, hp, hq,
            Subtype.ext_iff, ← hcd.eq_iff, c00, c10, c11, c20]
      rw [hdiag, Matrix.det_diagonal,
        Fintype.prod_eq_single ⟨i00, h00⟩ (fun x hx => if_neg (fun h => hx (Subtype.ext h)))]
      exact if_pos rfl
    exact hM _ (fun p q => rfl)
