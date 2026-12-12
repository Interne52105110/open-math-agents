import OMAStatements.S_mo_139026
import Mathlib

/-!
Transfer everything to complex matrices: `φ (a, b) = a + b i` is an injective map
`ℚ × ℚ → ℂ` turning the hand-rolled operations into the field operations, and `M r A`
is the complex matrix with entries `φ (A i j)`. The Chern-Weil discriminant identity is then
a trace computation, the Hermitian-Einstein part uses `D° = -A°` and `tr (X Xᴴ) = ‖X‖²`,
and the concrete rank-2 checks are evaluated by the kernel.
-/

open Matrix in
open OMA.S_mo_139026 in
theorem OMA.solution : type_of% @OMA.S_mo_139026.main := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ × ℚ → ℂ, ∀ z, φ z = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I :=
    ⟨_, fun _ => rfl⟩
  have hsI : star Complex.I = -Complex.I := by
    rw [← starRingEnd_apply]
    exact Complex.conj_I
  have hinj : ∀ z w, φ z = φ w → z = w := by
    intro z w h
    rw [hφ, hφ] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact Prod.ext h1 h2
  have h0 : φ (0, 0) = 0 := by rw [hφ]; simp
  have hreal : ∀ q : ℚ, φ (q, 0) = (q : ℂ) := by intro q; rw [hφ]; simp
  have hadd : ∀ z w, φ (cAdd z w) = φ z + φ w := by
    intro z w; rw [hφ, hφ, hφ]; simp only [cAdd]; push_cast; ring
  have hsub : ∀ z w, φ (cSub z w) = φ z - φ w := by
    intro z w; rw [hφ, hφ, hφ]; simp only [cSub]; push_cast; ring
  have hmul : ∀ z w, φ (cMul z w) = φ z * φ w := by
    intro z w; rw [hφ, hφ, hφ]; simp only [cMul]; push_cast
    linear_combination (-((z.2 : ℂ) * (w.2 : ℂ))) * Complex.I_sq
  have hconj : ∀ z, φ (cConj z) = star (φ z) := by
    intro z; rw [hφ, hφ]; simp only [cConj, star_add, star_mul', star_ratCast, hsI]; push_cast; ring
  have hns : ∀ z, ((cNormSq z : ℚ) : ℂ) = φ z * star (φ z) := by
    intro z; rw [hφ, cNormSq]; simp only [star_add, star_mul', star_ratCast, hsI]; push_cast
    linear_combination ((z.2 : ℂ) * (z.2 : ℂ)) * Complex.I_sq
  have hdivr : ∀ (t : ℚ × ℚ) (c : ℚ), φ (t.1 / c, t.2 / c) = φ t / c := by
    intro t c; rw [hφ, hφ]; push_cast; ring
  have hsum : ∀ n (f : Fin n → ℚ × ℚ), φ (finSumC n f) = ∑ i, φ (f i) := by
    intro n
    induction n with
    | zero => intro f; rw [finSumC, Fin.sum_univ_zero]; exact h0
    | succ n ih => intro f; rw [finSumC, hadd, ih, Fin.sum_univ_castSucc]
  have hsumQ : ∀ n (f : Fin n → ℚ), finSumQ n f = ∑ i, f i := by
    intro n
    induction n with
    | zero => intro f; rw [finSumQ, Fin.sum_univ_zero]
    | succ n ih => intro f; rw [finSumQ, ih, Fin.sum_univ_castSucc]
  obtain ⟨M, hM⟩ : ∃ M : ∀ r : ℕ, (Fin r → Fin r → ℚ × ℚ) → Matrix (Fin r) (Fin r) ℂ,
      ∀ r A i j, M r A i j = φ (A i j) :=
    ⟨fun _ A => Matrix.of fun i j => φ (A i j), fun _ _ _ _ => rfl⟩
  have hTr : ∀ r A, φ (matTr r A) = (M r A).trace := by
    intro r A; rw [matTr, hsum]
    exact Finset.sum_congr rfl (fun i _ => (hM r A i i).symm)
  have hMul : ∀ r A B, M r (matMul r A B) = M r A * M r B := by
    intro r A B; ext i j
    simp only [hM, Matrix.mul_apply, matMul, hsum, hmul]
  have hAdj : ∀ r A, M r (matAdj r A) = (M r A)ᴴ := by
    intro r A; ext i j
    simp only [hM, Matrix.conjTranspose_apply, matAdj, hconj]
  have hMsub : ∀ r A B, M r (matSub r A B) = M r A - M r B := by
    intro r A B; ext i j
    simp only [hM, Matrix.sub_apply, matSub, hsub]
  have hMadd : ∀ r A B, M r (matAdd r A B) = M r A + M r B := by
    intro r A B; ext i j
    simp only [hM, Matrix.add_apply, matAdd, hadd]
  have hMscale : ∀ r c A, M r (matScale r c A) = φ c • M r A := by
    intro r c A; ext i j
    simp only [hM, Matrix.smul_apply, smul_eq_mul, matScale, hmul]
  have hMid : ∀ r, M r (matId r) = 1 := by
    intro r; ext i j
    rw [hM, Matrix.one_apply]
    simp only [matId]
    split_ifs
    · rw [hreal, Rat.cast_one]
    · exact h0
  have hTF : ∀ r A, M r (matTraceFree r A) = M r A - ((M r A).trace / (r : ℂ)) • 1 := by
    intro r A
    rw [show matTraceFree r A = matSub r A (matScale r ((matTr r A).1 / (r : ℚ),
        (matTr r A).2 / (r : ℚ)) (matId r)) from rfl, hMsub, hMscale, hMid, hdivr, hTr,
      Rat.cast_natCast]
  have htr2 : ∀ (r : ℕ) (X Y : Matrix (Fin r) (Fin r) ℂ) (a b : ℂ),
      ((X - a • (1 : Matrix (Fin r) (Fin r) ℂ)) * (Y - b • 1)).trace =
        (X * Y).trace - b * X.trace - a * Y.trace + a * b * (r : ℂ) := by
    intro r X Y a b
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  have hrne : ∀ r : ℕ, 1 ≤ r → (r : ℂ) ≠ 0 := fun r hr => by
    exact_mod_cast (show r ≠ 0 by omega)
  have hP1φ : ∀ r : ℕ, 1 ≤ r → ∀ A D B : Fin r → Fin r → ℚ × ℚ,
      φ (bogomolovDisc r A D B) = ((2 * (r : ℚ) : ℚ) : ℂ) *
        ((M r (matTraceFree r B) * (M r (matTraceFree r B))ᴴ).trace -
          (M r (matTraceFree r A) * M r (matTraceFree r D)).trace) := by
    intro r hr A D B
    have hu : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (hrne r hr)
    rw [hTF, hTF, hTF]
    simp only [bogomolovDisc, chern2, chern1Sq, hsub, hmul, hreal, hTr, hMul, hAdj,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, htr2,
      star_div₀, star_natCast, ← Matrix.trace_conjTranspose]
    push_cast
    linear_combination (2 * ((M r A).trace * (M r D).trace - (M r B).trace * ((M r B)ᴴ).trace) *
      ((r : ℂ) * (r : ℂ)⁻¹ - 1)) * hu
  have cnn : ∀ z, 0 ≤ cNormSq z := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr A D B
    refine ⟨?_, ?_⟩
    · apply hinj
      rw [hTr, hTF, h0, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, div_mul_cancel₀ _ (hrne r hr), sub_self]
    · apply hinj
      rw [hP1φ r hr]
      simp only [hmul, hreal, hsub, hTr, hMul, hAdj]
  · intro r hr A D B lam hA hD hAD
    have hr0 := hrne r hr
    have hX : (M r A)ᴴ = M r A := by rw [← hAdj, hA]
    have hY : M r D = (lam : ℂ) • 1 - M r A := by
      have := congrArg (M r) hAD
      rw [hMadd, hMscale, hMid, hreal] at this
      rw [← this]; abel
    have hTFD : M r (matTraceFree r D) = -M r (matTraceFree r A) := by
      rw [hTF, hTF, hY, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, sub_div, mul_div_assoc, div_self hr0, mul_one, sub_smul]
      abel
    have hTFA : (M r (matTraceFree r A))ᴴ = M r (matTraceFree r A) := by
      rw [hTF, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        star_div₀, star_natCast, ← Matrix.trace_conjTranspose, hX]
    have hFr : ∀ A', ((matFrobSq r A' : ℚ) : ℂ) = (M r A' * (M r A')ᴴ).trace := by
      intro A'
      simp only [matFrobSq, hsumQ, Rat.cast_sum, hns]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, hM]
    have hFnn : ∀ A', 0 ≤ matFrobSq r A' := by
      intro A'
      rw [matFrobSq, hsumQ]
      exact Finset.sum_nonneg fun i _ => by
        rw [hsumQ]; exact Finset.sum_nonneg fun j _ => cnn _
    have hFz : ∀ A', (∀ i j, A' i j = (0, 0)) → matFrobSq r A' = 0 := by
      intro A' h
      rw [matFrobSq, hsumQ]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hsumQ]
        exact Finset.sum_eq_zero fun j _ => by rw [h i j]; simp [cNormSq]
    have key : ∀ A', matFrobSq r A' = 0 → ∀ i j, A' i j = (0, 0) := by
      intro A' h i j
      rw [matFrobSq, hsumQ] at h
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
        rw [hsumQ]; exact Finset.sum_nonneg fun j _ => cnn (A' i j))).mp h i (Finset.mem_univ i)
      rw [hsumQ] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => cnn (A' i j))).mp h1 j
        (Finset.mem_univ j)
      rw [cNormSq] at h2
      obtain ⟨a, b⟩ := mul_self_add_mul_self_eq_zero.mp h2
      exact Prod.ext a b
    have hdisc : bogomolovDisc r A D B =
        (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) := by
      apply hinj
      rw [hP1φ r hr, hTFD, Matrix.mul_neg, Matrix.trace_neg, hreal]
      push_cast
      rw [hFr, hFr, hTFA]
      ring
    refine ⟨hdisc, ?_, ?_⟩
    · rw [hdisc]
      exact mul_nonneg (by positivity) (add_nonneg (hFnn _) (hFnn _))
    · rw [hdisc]
      constructor
      · intro h
        have hrq : (2 : ℚ) * r ≠ 0 :=
          mul_ne_zero two_ne_zero (by exact_mod_cast (show r ≠ 0 by omega))
        have hs := (mul_eq_zero.mp h).resolve_left hrq
        have hA0 : matFrobSq r (matTraceFree r A) = 0 := by
          linarith [hFnn (matTraceFree r A), hFnn (matTraceFree r B)]
        have hB0 : matFrobSq r (matTraceFree r B) = 0 := by
          linarith [hFnn (matTraceFree r A), hFnn (matTraceFree r B)]
        have hA' := key _ hA0
        refine ⟨hA', fun i j => ?_, key _ hB0⟩
        apply hinj
        have := congrArg (fun X => X i j) hTFD
        simp only [hM, Matrix.neg_apply] at this
        rw [this, hA' i j, h0, neg_zero]
      · rintro ⟨hA', -, hB'⟩
        show 2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)) = 0
        rw [hFz _ hA', hFz _ hB']
        ring
  · intro r hr A D B alpha delta beta
    dsimp only
    have hr0 := hrne r hr
    have hTFeq : ∀ X a, M r (matTraceFree r (matAdd r X (matScale r a (matId r)))) =
        M r (matTraceFree r X) := by
      intro X a
      rw [hTF, hTF, hMadd, hMscale, hMid, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, add_div, mul_div_assoc, div_self hr0, mul_one, add_smul]
      abel
    refine ⟨fun i j => ?_, ?_⟩
    · have := congrArg (fun X => X i j) (hTFeq A alpha)
      simp only [hM] at this
      exact hinj _ _ this
    · apply hinj
      rw [hP1φ r hr, hP1φ r hr, hTFeq, hTFeq, hTFeq]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
