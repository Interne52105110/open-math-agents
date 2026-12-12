import OMAStatements.S_mo_125073
import Mathlib

/-!
Part 1: `X = A + I B` with `A = (X - Xᴴ)/2`, `B = -I (X + Xᴴ)/2`; traces of skew-Hermitian
matrices are purely imaginary. `gl_n` is reductive: `Y - tr Y • E₀₀ = ∑ Y i j [E i0, E 0j]`,
commutators have trace zero, central matrices are scalar.
Parts 2, 3, 4: direct computations.
-/

open OMA.S_mo_125073 in
theorem OMA.solution : type_of% @OMA.S_mo_125073.main := by
  -- block matrix product
  have hprod : ∀ (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) := by
    intro k m v₁ v₂ A₁ A₂
    ext r c
    rcases r with i | _ | i <;> rcases c with j | _ | j <;>
      simp [blockExt, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
  have hunip : ∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) := by
    intro z₁ z₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- unique decomposition
    intro n X
    have hs2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hsI : star (-Complex.I / 2) = Complex.I / 2 := by simp
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    refine ⟨((1 / 2 : ℂ) • (X - X.conjTranspose), (-Complex.I / 2) • (X + X.conjTranspose)),
      ⟨?_, ?_, ?_⟩, ?_⟩
    · show ((1 / 2 : ℂ) • (X - X.conjTranspose)).conjTranspose = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        hs2]
      module
    · show ((-Complex.I / 2) • (X + X.conjTranspose)).conjTranspose = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        hsI]
      module
    · show X = (1 / 2 : ℂ) • (X - X.conjTranspose) +
        Complex.I • ((-Complex.I / 2) • (X + X.conjTranspose))
      rw [smul_smul, hI]
      module
    · rintro ⟨A, B⟩ ⟨hA, hB, hX⟩
      have hA' : A.conjTranspose = -A := hA
      have hB' : B.conjTranspose = -B := hB
      have hX' : X = A + Complex.I • B := hX
      subst hX'
      have hc : (A + Complex.I • B).conjTranspose = -A + Complex.I • B := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB', Complex.star_def,
          Complex.conj_I]
        module
      rw [hc]
      have e2 : A + Complex.I • B + (-A + Complex.I • B) = (2 * Complex.I) • B := by module
      have hI2 : -Complex.I / 2 * (2 * Complex.I) = 1 := by
        linear_combination (-1 : ℂ) * Complex.I_mul_I
      rw [e2, smul_smul, hI2, one_smul]
      ext1
      · show A = (1 / 2 : ℂ) • (A + Complex.I • B - (-A + Complex.I • B))
        module
      · rfl
  · -- traces
    intro n A B hA hB
    have hA' : A.conjTranspose = -A := hA
    have hB' : B.conjTranspose = -B := hB
    have ha : star A.trace = -A.trace := by
      rw [← Matrix.trace_conjTranspose, hA', Matrix.trace_neg]
    have hb : star B.trace = -B.trace := by
      rw [← Matrix.trace_conjTranspose, hB', Matrix.trace_neg]
    have ha1 : A.trace.re = 0 := by
      have := congrArg Complex.re ha
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      linarith
    have hb1 : B.trace.re = 0 := by
      have := congrArg Complex.re hb
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
      linarith
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.add_im, Complex.mul_im, Complex.zero_im] at h1 h2
      constructor
      · apply Complex.ext
        · simpa using ha1
        · simp only [Complex.zero_im]
          linarith
      · apply Complex.ext
        · simpa using hb1
        · simp only [Complex.zero_im]
          linarith
    · rintro ⟨h1, h2⟩
      rw [h1, h2, mul_zero, add_zero]
  · -- gl_n reductive
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hbr : ∀ i j : Fin (k + 1),
        matBr (k + 1) (Matrix.single i 0 1) (Matrix.single 0 j 1) =
          Matrix.single i j 1 - if i = j then Matrix.single 0 0 1 else 0 := by
      intro i j
      show (Matrix.single i 0 (1 : ℂ) * Matrix.single 0 j (1 : ℂ) -
        Matrix.single 0 j (1 : ℂ) * Matrix.single i 0 (1 : ℂ) :
          Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) = _
      rw [Matrix.single_mul_single_same, mul_one]
      by_cases h : i = j
      · subst h
        rw [Matrix.single_mul_single_same, mul_one, if_pos rfl]
      · rw [Matrix.single_mul_single_of_ne (h := Ne.symm h), if_neg h]
    have hmemD : ∀ u v : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ,
        matBr (k + 1) u v ∈ derivedIdeal ℂ _ (matBr (k + 1)) :=
      fun u v => Submodule.subset_span ⟨u, v, rfl⟩
    have L : ∀ Y : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ,
        Y - Y.trace • Matrix.single 0 0 1 ∈ derivedIdeal ℂ _ (matBr (k + 1)) := by
      intro Y
      have e : Y - Y.trace • Matrix.single 0 0 1 = ∑ i, ∑ j,
          Y i j • matBr (k + 1) (Matrix.single i 0 1) (Matrix.single 0 j 1) := by
        simp only [hbr, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, ← Finset.sum_smul]
        rw [Matrix.trace]
        congr 1
        conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
        simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hmemD _ _)
    have hcen1 : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ∈ lieCenter ℂ _ (matBr (k + 1)) := by
      intro x
      show 1 * x - x * 1 = 0
      rw [one_mul, mul_one, sub_self]
    have htr1 : (Matrix.single 0 0 1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).trace = 1 := by
      simp
    have hD : derivedIdeal ℂ _ (matBr (k + 1)) ≤
        LinearMap.ker (Matrix.traceLinearMap (Fin (k + 1)) ℂ ℂ) := by
      rw [derivedIdeal, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
      show Matrix.trace (u * v - v * u) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have hn0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    constructor
    · rw [eq_top_iff]
      intro X _
      rw [Submodule.mem_sup]
      have hT : (Matrix.single 0 0 1 - (1 / ((k + 1 : ℕ) : ℂ)) •
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)).trace = 0 := by
        rw [Matrix.trace_sub, Matrix.trace_smul, htr1, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, one_div, inv_mul_cancel₀ hn0, sub_self]
      have h2 := L (Matrix.single 0 0 1 - (1 / ((k + 1 : ℕ) : ℂ)) • 1)
      rw [hT, zero_smul, sub_zero] at h2
      refine ⟨(X - X.trace • Matrix.single 0 0 1) +
        X.trace • (Matrix.single 0 0 1 - (1 / ((k + 1 : ℕ) : ℂ)) • 1),
        Submodule.add_mem _ (L X) (Submodule.smul_mem _ _ h2),
        (X.trace / ((k + 1 : ℕ) : ℂ)) • 1, Submodule.smul_mem _ _ hcen1, ?_⟩
      module
    · rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      obtain ⟨hxD, hxZ⟩ := hx
      have htr : x.trace = 0 := hD hxD
      have hz : ∀ y, matBr (k + 1) x y = 0 := hxZ
      obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
        (M := x) (fun i j _ => (sub_eq_zero.mp (hz (Matrix.single i j 1))).symm)
      rw [Submodule.mem_bot, ← hc]
      rw [← hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at htr
      have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_left hn0
      rw [hc0, map_zero]
  · intro z₁ z₂
    refine ⟨hunip z₁ z₂, ?_⟩
    show unipLie z₁ * unipLie z₂ - unipLie z₂ * unipLie z₁ = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipLie]
  · intro z h
    rcases h with h | ⟨m, hm, h⟩
    · have := congrFun (congrFun h 1) 1
      simpa [isUnitary, unipMat, Matrix.mul_apply, Fin.sum_univ_two] using this
    · have hp : ∀ j : ℕ, unipMat z ^ j = unipMat ((j : ℂ) * z) := by
        intro j
        induction j with
        | zero =>
          rw [pow_zero, Nat.cast_zero, zero_mul]
          ext i l
          fin_cases i <;> fin_cases l <;> simp [unipMat]
        | succ j ih => rw [pow_succ, ih, hunip]; congr 1; push_cast; ring
      rw [hp] at h
      have hmz : (m : ℂ) * z = 0 := by simpa [unipMat] using congrFun (congrFun h 0) 1
      exact (mul_eq_zero.mp hmz).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · intro φ hφ w m hm hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hw
      exact zero_ne_one hw
    have h1 : φ 1 = 0 := by
      have := hφ 1 1 one_ne_zero one_ne_zero
      rw [mul_one] at this
      linear_combination -this
    have hpow : ∀ j : ℕ, φ (w ^ j) = (j : ℂ) * φ w := by
      intro j
      induction j with
      | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
      | succ j ih =>
        rw [pow_succ, hφ _ _ (pow_ne_zero _ hw0) hw0, ih]
        push_cast
        ring
    have := hpow m
    rw [hw, h1] at this
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp this.symm).resolve_left hm0
  · intro ψ hψ h1 hI a b
    let f : ℂ →+ ℂ := AddMonoidHom.mk' ψ hψ
    have ha : ψ (a : ℂ) = 0 := by
      have := map_ratCast_smul f ℂ ℂ a 1
      simp only [f, AddMonoidHom.mk'_apply, smul_eq_mul, mul_one, h1, mul_zero] at this
      exact this
    have hb : ψ ((b : ℂ) * Complex.I) = 0 := by
      have := map_ratCast_smul f ℂ ℂ b Complex.I
      simp only [f, AddMonoidHom.mk'_apply, smul_eq_mul, hI, mul_zero] at this
      exact this
    rw [hψ, ha, hb, add_zero]
  · intro k m v₁ v₂ A₁ A₂
    refine ⟨hprod k m v₁ v₂ A₁ A₂, ?_, ?_, ?_, ?_⟩
    · ext r c
      rcases r with i | _ | i <;> rcases c with j | _ | j <;> simp [blockExt, Matrix.one_apply]
    · rw [hprod, hprod, one_mul, mul_one, add_comm]
    · ext r c
      rcases r with i | _ | i <;> rcases c with j | _ | j <;>
        simp [blockExt, pow_two, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
    · constructor
      · intro h
        refine ⟨funext fun i => ?_, ?_⟩
        · have := congrFun (congrFun h (Sum.inl i)) (Sum.inr (Sum.inl ()))
          simpa [blockExt] using this
        · ext i j
          have := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
          simpa [blockExt] using this
      · rintro ⟨rfl, rfl⟩
        rfl
