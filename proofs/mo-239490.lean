import OMAStatements.S_mo_239490

/-!
The statement fails for `p = 2` and the cyclic cubic field `K = ℚ[X]/(X³ + X² - 10X - 8)` of
conductor `31`, in which `2` splits completely (a common index divisor, as in Dedekind's example).

* `X³ + X² - 10X - 8` has no root modulo `3`, hence is irreducible, and `K` has degree `3`.
* With `β = (α² + α)/2` (a root of `X³ - 10X² + 23X + 2`), the integral family `1, α, β` has
  trace matrix `[[3, -1, 10], [-1, 21, 7], [10, 7, 54]]` of determinant `961 = 31²`. The field
  discriminant divides it up to a square factor, so it is odd (`discr_K_odd`).
* By Hensel's lemma the cubic has three distinct roots in `ℤ₂` (near `1`, `0` and `2`), which
  give three embeddings `ψ₁, ψ₂, ψ₃ : K → ℚ₂` with `Tr(x) = ψ₁ x + ψ₂ x + ψ₃ x` (`trace_padic`,
  checked on `1, α, α²` by Newton's identities).
* For any algebraic integer `θ`, the values `wₖ = ψₖ θ` lie in `ℤ₂`, and the discriminant of
  `1, θ, θ²` is `det (∑ₖ wₖ^(i+j)) = ((w₂ - w₁)(w₃ - w₁)(w₃ - w₂))²`. Two of the three `wₖ` have
  the same residue modulo `2`, so this integer is even (`two_dvd_discr`).

So `2` does not divide the discriminant of `K`, but it divides the discriminant of the powers
of every algebraic integer of `K`.
-/

open Polynomial

namespace MO239490

/-! ### The cubic field -/

theorem irreducible_mod3 : Irreducible (X ^ 3 + X ^ 2 - C 10 * X - C 8 : (ZMod 3)[X]) := by
  have hdeg : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : (ZMod 3)[X]).natDegree = 3 := by
    compute_degree!
  have hmon : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : (ZMod 3)[X]).Monic := by
    monicity!
  have hne1 : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : (ZMod 3)[X]) ≠ 1 := by
    intro h
    have h' := congrArg natDegree h
    rw [hdeg, natDegree_one] at h'
    exact absurd h' (by norm_num)
  rw [hmon.irreducible_iff_lt_natDegree_lt hne1]
  intro q hq hqd hdvd
  rw [hdeg, Finset.mem_Ioc] at hqd
  have h1 : q.natDegree = 1 := by omega
  obtain ⟨c, hqe⟩ : ∃ c, q = X + C c := ⟨_, hq.eq_X_add_C h1⟩
  have hroot : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : (ZMod 3)[X]).eval (-c) = 0 := by
    apply eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
    rw [hqe]
    simp
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hroot
  have hall : ∀ x : ZMod 3, x ^ 3 + x ^ 2 - 10 * x - 8 ≠ 0 := by decide
  exact hall _ hroot

theorem irreducible_int : Irreducible (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℤ[X]) := by
  have hmon : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℤ[X]).Monic := by
    monicity!
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ hmon ?_
  have e : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℤ[X]).map (Int.castRingHom (ZMod 3))
      = X ^ 3 + X ^ 2 - C 10 * X - C 8 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [map_ofNat (Int.castRingHom (ZMod 3)) 10, map_ofNat (Int.castRingHom (ZMod 3)) 8]
  rw [e]
  exact irreducible_mod3

/-- The cubic `X³ + X² - 10X - 8` (conductor `31`). -/
noncomputable def f : ℚ[X] := X ^ 3 + X ^ 2 - C 10 * X - C 8

theorem f_monic : f.Monic := by
  unfold f
  monicity!

theorem f_natDegree : f.natDegree = 3 := by
  unfold f
  compute_degree!

theorem f_ne_zero : f ≠ 0 := f_monic.ne_zero

theorem f_irreducible : Irreducible f := by
  have hmon : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℤ[X]).Monic := by
    monicity!
  have h := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmon).mp irreducible_int
  have e : (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℤ[X]).map (algebraMap ℤ ℚ) = f := by
    simp only [f, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [map_ofNat (algebraMap ℤ ℚ) 10, map_ofNat (algebraMap ℤ ℚ) 8]
  rwa [e] at h

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

/-- The cyclic cubic field of conductor `31`. -/
abbrev K := AdjoinRoot f

/-- A root of `f`. -/
noncomputable def α : K := AdjoinRoot.root f

theorem hα : α ^ 3 + α ^ 2 - 10 * α - 8 = 0 := by
  have h : aeval α (X ^ 3 + X ^ 2 - C 10 * X - C 8 : ℚ[X]) = 0 := by
    have h' := AdjoinRoot.aeval_eq (f := f) f
    rw [AdjoinRoot.mk_self] at h'
    exact h'
  simpa using h

instance : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := (AdjoinRoot.powerBasis f_ne_zero).finite

theorem finrank_K : Module.finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis f_ne_zero).finrank, AdjoinRoot.powerBasis_dim, f_natDegree]

/-! ### Traces -/

/-- The power basis `1, α, α²`, indexed by `Fin 3`. -/
noncomputable def b3 : Module.Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis f_ne_zero).basis.reindex (finCongr f_natDegree)

theorem b3_apply (i : Fin 3) : b3 i = α ^ (i : ℕ) := by
  rw [b3, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem b3_0 : b3 0 = 1 := by simp [b3_apply]

theorem b3_1 : b3 1 = α := by simp [b3_apply]

theorem b3_2 : b3 2 = α ^ 2 := by simp [b3_apply]

theorem trace_eq (x : K) : Algebra.trace ℚ K x = ∑ i : Fin 3, b3.repr (x * b3 i) i := by
  rw [Algebra.trace_eq_matrix_trace b3, Matrix.trace]
  simp [Algebra.leftMulMatrix_eq_repr_mul]

theorem repr_lin (y : K) (c₀ c₁ c₂ : ℚ)
    (h : y = algebraMap ℚ K c₀ * b3 0 + algebraMap ℚ K c₁ * b3 1 + algebraMap ℚ K c₂ * b3 2)
    (i : Fin 3) : b3.repr y i = ![c₀, c₁, c₂] i := by
  rw [h]
  simp only [← Algebra.smul_def, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply]
  fin_cases i <;> simp

theorem trace_α : Algebra.trace ℚ K α = -1 := by
  have h0 := repr_lin (α * b3 0) 0 1 0 (by
    rw [b3_0, b3_1, b3_2, map_zero, map_one]
    ring) 0
  have h1 := repr_lin (α * b3 1) 0 0 1 (by
    rw [b3_0, b3_1, b3_2, map_zero, map_one]
    ring) 1
  have h2 := repr_lin (α * b3 2) 8 10 (-1) (by
    rw [b3_0, b3_1, b3_2, map_neg, map_one, map_ofNat, map_ofNat]
    linear_combination hα) 2
  rw [trace_eq, Fin.sum_univ_three, h0, h1, h2]
  simp

theorem trace_α2 : Algebra.trace ℚ K (α ^ 2) = 21 := by
  have h0 := repr_lin (α ^ 2 * b3 0) 0 0 1 (by
    rw [b3_0, b3_1, b3_2, map_zero, map_one]
    ring) 0
  have h1 := repr_lin (α ^ 2 * b3 1) 8 10 (-1) (by
    rw [b3_0, b3_1, b3_2, map_neg, map_one, map_ofNat, map_ofNat]
    linear_combination hα) 1
  have h2 := repr_lin (α ^ 2 * b3 2) (-8) (-2) 11 (by
    rw [b3_0, b3_1, b3_2, map_neg, map_neg, map_ofNat, map_ofNat, map_ofNat]
    linear_combination (α - 1) * hα) 2
  rw [trace_eq, Fin.sum_univ_three, h0, h1, h2]
  simp
  norm_num

theorem trace_const (c : ℚ) : Algebra.trace ℚ K (algebraMap ℚ K c) = 3 * c := by
  rw [Algebra.trace_algebraMap, finrank_K]
  simp

theorem trace_mul_left (c : ℚ) (y : K) :
    Algebra.trace ℚ K (algebraMap ℚ K c * y) = c * Algebra.trace ℚ K y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The trace of `c₀ + c₁ α + c₂ α²`. -/
theorem trace_lin (c₀ c₁ c₂ : ℚ) :
    Algebra.trace ℚ K (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * α + algebraMap ℚ K c₂ * α ^ 2)
      = 3 * c₀ - c₁ + 21 * c₂ := by
  rw [map_add, map_add, trace_const, trace_mul_left, trace_mul_left, trace_α, trace_α2]
  ring

/-! ### The field discriminant is odd -/

open NumberField

theorem α_integral : IsIntegral ℤ α := by
  refine ⟨X ^ 3 + X ^ 2 - C 10 * X - C 8, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [map_ofNat (algebraMap ℤ K) 10, map_ofNat (algebraMap ℤ K) 8]
  exact hα

/-- `β = (α² + α) / 2` is an algebraic integer. -/
noncomputable def β : K := (α ^ 2 + α) / 2

theorem hβ : β ^ 3 - 10 * β ^ 2 + 23 * β + 2 = 0 := by
  unfold β
  linear_combination (1 / 8 : K) * (α ^ 3 + 2 * α ^ 2 - 9 * α - 2) * hα

theorem β_integral : IsIntegral ℤ β := by
  refine ⟨X ^ 3 - C 10 * X ^ 2 + C 23 * X + C 2, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [map_ofNat (algebraMap ℤ K) 10, map_ofNat (algebraMap ℤ K) 23, map_ofNat (algebraMap ℤ K) 2]
  exact hβ

/-- `α` as an algebraic integer. -/
noncomputable def αO : 𝓞 K := ⟨α, α_integral⟩

/-- `β` as an algebraic integer. -/
noncomputable def βO : 𝓞 K := ⟨β, β_integral⟩

theorem coe_αO : algebraMap (𝓞 K) K αO = α := rfl

theorem coe_βO : algebraMap (𝓞 K) K βO = β := rfl

theorem αβ : α * β = 4 + 5 * α := by
  unfold β
  linear_combination (1 / 2 : K) * hα

theorem ββ : β * β = 2 + 2 * α + 5 * β := by
  unfold β
  linear_combination ((α + 1) / 4) * hα

theorem t1 : Algebra.trace ℚ K 1 = 3 := by
  have h := trace_const 1
  rwa [map_one, mul_one] at h

theorem trace_β : Algebra.trace ℚ K β = 10 := by
  have h := trace_lin 0 (1 / 2) (1 / 2)
  have e : algebraMap ℚ K 0 + algebraMap ℚ K (1 / 2) * α + algebraMap ℚ K (1 / 2) * α ^ 2 = β := by
    unfold β
    simp only [map_zero, map_div₀, map_one, map_ofNat]
    ring
  rw [e] at h
  rw [h]
  norm_num

theorem trace_αα : Algebra.trace ℚ K (α * α) = 21 := by
  rw [← sq, trace_α2]

theorem trace_αβ : Algebra.trace ℚ K (α * β) = 7 := by
  have h := trace_lin 4 5 0
  have e : algebraMap ℚ K 4 + algebraMap ℚ K 5 * α + algebraMap ℚ K 0 * α ^ 2 = α * β := by
    rw [αβ]
    simp only [map_zero, map_ofNat]
    ring
  rw [e] at h
  rw [h]
  norm_num

theorem trace_ββ : Algebra.trace ℚ K (β * β) = 54 := by
  have h := trace_lin 2 (9 / 2) (5 / 2)
  have e : algebraMap ℚ K 2 + algebraMap ℚ K (9 / 2) * α + algebraMap ℚ K (5 / 2) * α ^ 2
      = β * β := by
    rw [ββ]
    unfold β
    simp only [map_div₀, map_ofNat]
    ring
  rw [e] at h
  rw [h]
  norm_num

theorem tr_int (x : 𝓞 K) :
    ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℚ) = Algebra.trace ℚ K (algebraMap (𝓞 K) K x) := by
  have h := Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := K) x
  rw [h]
  simp

/-- The family `1, α, β` of algebraic integers. -/
noncomputable def fam : Fin 3 → 𝓞 K := ![1, αO, βO]

theorem fam_0 : algebraMap (𝓞 K) K (fam 0) = 1 := by simp [fam]

theorem fam_1 : algebraMap (𝓞 K) K (fam 1) = α := rfl

theorem fam_2 : algebraMap (𝓞 K) K (fam 2) = β := rfl

theorem discr_fam : Algebra.discr ℤ fam = 961 := by
  have key : ((Algebra.discr ℤ fam : ℤ) : ℚ)
      = Matrix.det (!![3, -1, 10; -1, 21, 7; 10, 7, 54] : Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [Algebra.discr_def]
    show (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ fam).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, eq_intCast, tr_int, map_mul]
    fin_cases i <;> fin_cases j
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 0) * algebraMap (𝓞 K) K (fam 0)) = 3
      rw [fam_0, mul_one, t1]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 0) * algebraMap (𝓞 K) K (fam 1)) = -1
      rw [fam_0, fam_1, one_mul, trace_α]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 0) * algebraMap (𝓞 K) K (fam 2)) = 10
      rw [fam_0, fam_2, one_mul, trace_β]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 1) * algebraMap (𝓞 K) K (fam 0)) = -1
      rw [fam_0, fam_1, mul_one, trace_α]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 1) * algebraMap (𝓞 K) K (fam 1)) = 21
      rw [fam_1, trace_αα]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 1) * algebraMap (𝓞 K) K (fam 2)) = 7
      rw [fam_1, fam_2, trace_αβ]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 2) * algebraMap (𝓞 K) K (fam 0)) = 10
      rw [fam_0, fam_2, mul_one, trace_β]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 2) * algebraMap (𝓞 K) K (fam 1)) = 7
      rw [fam_1, fam_2, mul_comm, trace_αβ]
    · show Algebra.trace ℚ K (algebraMap (𝓞 K) K (fam 2) * algebraMap (𝓞 K) K (fam 2)) = 54
      rw [fam_2, trace_ββ]
  have h961 : ((Algebra.discr ℤ fam : ℤ) : ℚ) = ((961 : ℤ) : ℚ) := by
    rw [key, Matrix.det_fin_three]
    simp
    norm_num
  exact Int.cast_injective h961

theorem discr_K_odd : ¬ (2 : ℤ) ∣ NumberField.discr K := by
  intro h2
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_K]
  have hω : Algebra.discr ℤ ((RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard))
      = NumberField.discr K := NumberField.discr_eq_discr K _
  have hP : fam = (Matrix.map (fun i j : Fin 3 =>
        ((RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)).repr (fam i) j)
        (algebraMap ℤ (𝓞 K))).mulVec
      ((RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)) := by
    funext i
    conv_lhs => rw [← ((RingOfIntegers.basis K).reindex
      (Fintype.equivFinOfCardEq hcard)).sum_repr (fam i)]
    simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
    rfl
  have hd := Algebra.discr_of_matrix_mulVec (A := ℤ)
    ((RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard))
    (fun i j : Fin 3 =>
      ((RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)).repr (fam i) j)
  rw [← hP, discr_fam, hω] at hd
  have h3 : (2 : ℤ) ∣ 961 := by
    rw [hd]
    exact Dvd.dvd.mul_left h2 _
  norm_num at h3

/-! ### Three 2-adic roots -/

/-- The cubic over `ℤ`. -/
noncomputable def fZ : ℤ[X] := X ^ 3 + X ^ 2 - C 10 * X - C 8

theorem fZ_aeval (a : ℤ_[2]) : aeval a fZ = a ^ 3 + a ^ 2 - 10 * a - 8 := by
  simp [fZ]
  rw [map_ofNat (aeval a) 10, map_ofNat (aeval a) 8]

theorem fZ_deriv_aeval (a : ℤ_[2]) : aeval a (derivative fZ) = 3 * a ^ 2 + 2 * a - 10 := by
  simp [fZ]
  rw [map_ofNat (aeval a) 3, map_ofNat (aeval a) 2, map_ofNat (aeval a) 10]

theorem norm_two : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
  simpa using PadicInt.norm_p (p := 2)

theorem odd_norm (k : ℤ) (hk : ¬ (2 : ℤ) ∣ k) : ‖(k : ℤ_[2])‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (fun h => hk ?_))
  have h' := (PadicInt.norm_int_lt_one_iff_dvd k).mp h
  exact_mod_cast h'

theorem roots : ∃ z₁ z₂ z₃ : ℤ_[2], aeval z₁ fZ = 0 ∧ aeval z₂ fZ = 0 ∧ aeval z₃ fZ = 0 ∧
    z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ := by
  -- derivative norms at 1, 0, 2
  have d1 : ‖aeval (1 : ℤ_[2]) (derivative fZ)‖ = 1 := by
    rw [fZ_deriv_aeval, show (3 * (1 : ℤ_[2]) ^ 2 + 2 * 1 - 10) = ((-5 : ℤ) : ℤ_[2]) by
      push_cast; norm_num]
    exact odd_norm (-5) (by norm_num)
  have d0 : ‖aeval (0 : ℤ_[2]) (derivative fZ)‖ = 2⁻¹ := by
    rw [fZ_deriv_aeval, show (3 * (0 : ℤ_[2]) ^ 2 + 2 * 0 - 10) = 2 * ((-5 : ℤ) : ℤ_[2]) by
      push_cast; norm_num, norm_mul, norm_two, odd_norm (-5) (by norm_num), mul_one]
  have d2 : ‖aeval (2 : ℤ_[2]) (derivative fZ)‖ = 2⁻¹ := by
    rw [fZ_deriv_aeval, show (3 * (2 : ℤ_[2]) ^ 2 + 2 * 2 - 10) = 2 * ((3 : ℤ) : ℤ_[2]) by
      push_cast; norm_num, norm_mul, norm_two, odd_norm 3 (by norm_num), mul_one]
  -- values at 1, 0, 2
  have v1 : ‖aeval (1 : ℤ_[2]) fZ‖ < 1 := by
    rw [fZ_aeval, show ((1 : ℤ_[2]) ^ 3 + 1 ^ 2 - 10 * 1 - 8) = ((-16 : ℤ) : ℤ_[2]) by
      push_cast; norm_num]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (by norm_num)
  have v0 : ‖aeval (0 : ℤ_[2]) fZ‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    rw [fZ_aeval, show ((0 : ℤ_[2]) ^ 3 + 0 ^ 2 - 10 * 0 - 8) = ((-8 : ℤ) : ℤ_[2]) by
      push_cast; norm_num]
    have h := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := -8) (n := 3)).mpr (by norm_num)
    exact_mod_cast h
  have v2 : ‖aeval (2 : ℤ_[2]) fZ‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
    rw [fZ_aeval, show ((2 : ℤ_[2]) ^ 3 + 2 ^ 2 - 10 * 2 - 8) = ((-16 : ℤ) : ℤ_[2]) by
      push_cast; norm_num]
    have h := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := -16) (n := 4)).mpr (by norm_num)
    exact_mod_cast h
  obtain ⟨z₁, hz₁, hn₁, -, -⟩ := hensels_lemma (F := fZ) (a := (1 : ℤ_[2])) (by
    rw [d1]
    simpa using v1)
  obtain ⟨z₂, hz₂, hn₂, -, -⟩ := hensels_lemma (F := fZ) (a := (0 : ℤ_[2])) (by
    rw [d0]
    refine lt_of_le_of_lt v0 ?_
    norm_num)
  obtain ⟨z₃, hz₃, hn₃, -, -⟩ := hensels_lemma (F := fZ) (a := (2 : ℤ_[2])) (by
    rw [d2]
    refine lt_of_le_of_lt v2 ?_
    norm_num)
  rw [d1] at hn₁
  rw [d0, sub_zero] at hn₂
  rw [d2] at hn₃
  refine ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, ?_, ?_, ?_⟩
  · intro h
    rw [← h] at hn₂
    have h1 : ‖(1 : ℤ_[2])‖ ≤ max ‖z₁‖ ‖-(z₁ - 1)‖ := by
      have h2 := PadicInt.nonarchimedean z₁ (-(z₁ - 1))
      rwa [show z₁ + -(z₁ - 1) = 1 by ring] at h2
    rw [norm_one, norm_neg] at h1
    have h3 : max ‖z₁‖ ‖z₁ - 1‖ < 1 := max_lt (lt_trans hn₂ (by norm_num)) hn₁
    linarith
  · intro h
    rw [← h] at hn₃
    have h1 : ‖(1 : ℤ_[2])‖ ≤ max ‖z₁ - 1‖ ‖-(z₁ - 2)‖ := by
      have h2 := PadicInt.nonarchimedean (z₁ - 1) (-(z₁ - 2))
      rwa [show z₁ - 1 + -(z₁ - 2) = 1 by ring] at h2
    rw [norm_one, norm_neg] at h1
    have h3 : max ‖z₁ - 1‖ ‖z₁ - 2‖ < 1 := max_lt hn₁ (lt_trans hn₃ (by norm_num))
    linarith
  · intro h
    rw [← h] at hn₃
    have h1 : ‖(2 : ℤ_[2])‖ ≤ max ‖z₂‖ ‖-(z₂ - 2)‖ := by
      have h2 := PadicInt.nonarchimedean z₂ (-(z₂ - 2))
      rwa [show z₂ + -(z₂ - 2) = 2 by ring] at h2
    rw [norm_two, norm_neg] at h1
    have h3 : max ‖z₂‖ ‖z₂ - 2‖ < 2⁻¹ := max_lt hn₂ hn₃
    linarith

/-- Newton's identities for three distinct roots of the cubic in a field. -/
theorem vieta {F : Type*} [Field F] [CharZero F] {r₁ r₂ r₃ : F}
    (h1 : r₁ ^ 3 + r₁ ^ 2 - 10 * r₁ - 8 = 0) (h2 : r₂ ^ 3 + r₂ ^ 2 - 10 * r₂ - 8 = 0)
    (h3 : r₃ ^ 3 + r₃ ^ 2 - 10 * r₃ - 8 = 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    r₁ + r₂ + r₃ = -1 ∧ r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 21 := by
  have s12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + r₁ + r₂ - 10 = 0 := by
    have h : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + r₁ + r₂ - 10) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h12)
  have s13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 + r₁ + r₃ - 10 = 0 := by
    have h : (r₁ - r₃) * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 + r₁ + r₃ - 10) = 0 := by
      linear_combination h1 - h3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h13)
  have s23 : r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 + r₂ + r₃ - 10 = 0 := by
    have h : (r₂ - r₃) * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 + r₂ + r₃ - 10) = 0 := by
      linear_combination h2 - h3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
  have hE : r₁ + r₂ + r₃ = -1 := by
    have h : (r₂ - r₃) * (r₁ + r₂ + r₃ + 1) = 0 := by
      linear_combination s12 - s13
    have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
    linear_combination h'
  refine ⟨hE, ?_⟩
  have h : (3 : F) * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 - 21) = 0 := by
    linear_combination 2 * s12 + 2 * s13 + 2 * s23 - (r₁ + r₂ + r₃ + 3) * hE
  have h' := (mul_eq_zero.mp h).resolve_left (by norm_num)
  linear_combination h'

/-! ### 2-adic embeddings of the field -/

/-- The embedding of `K` into `ℚ₂` sending `α` to a root `ρ`. -/
noncomputable def ψ (ρ : ℚ_[2]) (hρ : ρ ^ 3 + ρ ^ 2 - 10 * ρ - 8 = 0) : K →ₐ[ℚ] ℚ_[2] :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℚ_[2]) ρ (by
    simp only [f, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simpa using hρ)

theorem ψ_α (ρ : ℚ_[2]) (hρ : ρ ^ 3 + ρ ^ 2 - 10 * ρ - 8 = 0) : ψ ρ hρ α = ρ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem trace_padic {ρ₁ ρ₂ ρ₃ : ℚ_[2]} (h1 : ρ₁ ^ 3 + ρ₁ ^ 2 - 10 * ρ₁ - 8 = 0)
    (h2 : ρ₂ ^ 3 + ρ₂ ^ 2 - 10 * ρ₂ - 8 = 0) (h3 : ρ₃ ^ 3 + ρ₃ ^ 2 - 10 * ρ₃ - 8 = 0)
    (h12 : ρ₁ ≠ ρ₂) (h13 : ρ₁ ≠ ρ₃) (h23 : ρ₂ ≠ ρ₃) (x : K) :
    algebraMap ℚ ℚ_[2] (Algebra.trace ℚ K x) = ψ ρ₁ h1 x + ψ ρ₂ h2 x + ψ ρ₃ h3 x := by
  obtain ⟨hE, hP⟩ := vieta h1 h2 h3 h12 h13 h23
  have key : (Algebra.linearMap ℚ ℚ_[2]) ∘ₗ (Algebra.trace ℚ K)
      = (ψ ρ₁ h1).toLinearMap + (ψ ρ₂ h2).toLinearMap + (ψ ρ₃ h3).toLinearMap := by
    apply b3.ext
    intro i
    fin_cases i
    · show algebraMap ℚ ℚ_[2] (Algebra.trace ℚ K (b3 0))
        = ψ ρ₁ h1 (b3 0) + ψ ρ₂ h2 (b3 0) + ψ ρ₃ h3 (b3 0)
      rw [b3_0, t1, map_one, map_one, map_one, map_ofNat]
      norm_num
    · show algebraMap ℚ ℚ_[2] (Algebra.trace ℚ K (b3 1))
        = ψ ρ₁ h1 (b3 1) + ψ ρ₂ h2 (b3 1) + ψ ρ₃ h3 (b3 1)
      rw [b3_1, trace_α, ψ_α, ψ_α, ψ_α, hE, map_neg, map_one]
    · show algebraMap ℚ ℚ_[2] (Algebra.trace ℚ K (b3 2))
        = ψ ρ₁ h1 (b3 2) + ψ ρ₂ h2 (b3 2) + ψ ρ₃ h3 (b3 2)
      rw [b3_2, trace_α2, map_pow, map_pow, map_pow, ψ_α, ψ_α, ψ_α, hP, map_ofNat]
  exact LinearMap.congr_fun key x

theorem integral_image (g : K →ₐ[ℚ] ℚ_[2]) (w : 𝓞 K) :
    ∃ z : ℤ_[2], (z : ℚ_[2]) = g (algebraMap (𝓞 K) K w) := by
  have h1 : IsIntegral ℤ (g (algebraMap (𝓞 K) K w)) :=
    map_isIntegral_int g (RingOfIntegers.isIntegral_coe w)
  have h2 : IsIntegral ℤ_[2] (g (algebraMap (𝓞 K) K w)) := h1.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨z, hz⟩

/-! ### Every power discriminant is even -/

theorem pigeon : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide

theorem norm_lt_one_of_toZMod_eq {x y : ℤ_[2]} (h : PadicInt.toZMod x = PadicInt.toZMod y) :
    ‖y - x‖ < 1 := by
  have h1 : y - x ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h1
  exact h1

theorem two_dvd_discr (θ : 𝓞 K) (n : ℕ) (hn : n = 3) :
    (2 : ℤ) ∣ Algebra.discr ℤ (fun i : Fin n => θ ^ (i : ℕ)) := by
  subst hn
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, h12, h13, h23⟩ := roots
  rw [fZ_aeval] at hz₁ hz₂ hz₃
  have e₁ : (z₁ : ℚ_[2]) ^ 3 + (z₁ : ℚ_[2]) ^ 2 - 10 * (z₁ : ℚ_[2]) - 8 = 0 := by
    exact_mod_cast congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hz₁
  have e₂ : (z₂ : ℚ_[2]) ^ 3 + (z₂ : ℚ_[2]) ^ 2 - 10 * (z₂ : ℚ_[2]) - 8 = 0 := by
    exact_mod_cast congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hz₂
  have e₃ : (z₃ : ℚ_[2]) ^ 3 + (z₃ : ℚ_[2]) ^ 2 - 10 * (z₃ : ℚ_[2]) - 8 = 0 := by
    exact_mod_cast congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hz₃
  have n12 : (z₁ : ℚ_[2]) ≠ z₂ := fun h => h12 (PadicInt.ext h)
  have n13 : (z₁ : ℚ_[2]) ≠ z₃ := fun h => h13 (PadicInt.ext h)
  have n23 : (z₂ : ℚ_[2]) ≠ z₃ := fun h => h23 (PadicInt.ext h)
  obtain ⟨w₁, hw₁⟩ := integral_image (ψ _ e₁) θ
  obtain ⟨w₂, hw₂⟩ := integral_image (ψ _ e₂) θ
  obtain ⟨w₃, hw₃⟩ := integral_image (ψ _ e₃) θ
  -- the trace form in terms of the three embeddings
  have hM : ∀ i j : ℕ, ((Algebra.trace ℤ (𝓞 K) (θ ^ i * θ ^ j) : ℤ) : ℚ_[2])
      = (w₁ : ℚ_[2]) ^ i * (w₁ : ℚ_[2]) ^ j + (w₂ : ℚ_[2]) ^ i * (w₂ : ℚ_[2]) ^ j
        + (w₃ : ℚ_[2]) ^ i * (w₃ : ℚ_[2]) ^ j := by
    intro i j
    have h := trace_padic e₁ e₂ e₃ n12 n13 n23 (algebraMap (𝓞 K) K (θ ^ i * θ ^ j))
    have hx : algebraMap (𝓞 K) K (θ ^ i * θ ^ j)
        = (algebraMap (𝓞 K) K θ) ^ i * (algebraMap (𝓞 K) K θ) ^ j := by
      rw [map_mul, map_pow, map_pow]
    have r1 : ψ _ e₁ (algebraMap (𝓞 K) K (θ ^ i * θ ^ j))
        = (w₁ : ℚ_[2]) ^ i * (w₁ : ℚ_[2]) ^ j := by
      rw [hx, map_mul, map_pow, map_pow, ← hw₁]
    have r2 : ψ _ e₂ (algebraMap (𝓞 K) K (θ ^ i * θ ^ j))
        = (w₂ : ℚ_[2]) ^ i * (w₂ : ℚ_[2]) ^ j := by
      rw [hx, map_mul, map_pow, map_pow, ← hw₂]
    have r3 : ψ _ e₃ (algebraMap (𝓞 K) K (θ ^ i * θ ^ j))
        = (w₃ : ℚ_[2]) ^ i * (w₃ : ℚ_[2]) ^ j := by
      rw [hx, map_mul, map_pow, map_pow, ← hw₃]
    rw [r1, r2, r3, ← tr_int] at h
    rw [← h]
    simp
  have hdet : ((Algebra.discr ℤ (fun i : Fin 3 => θ ^ (i : ℕ)) : ℤ) : ℚ_[2])
      = (((w₂ : ℚ_[2]) - w₁) * ((w₃ : ℚ_[2]) - w₁) * ((w₃ : ℚ_[2]) - w₂)) ^ 2 := by
    rw [Algebra.discr_def]
    show (Int.castRingHom ℚ_[2]) (Algebra.traceMatrix ℤ (fun i : Fin 3 => θ ^ (i : ℕ))).det = _
    rw [RingHom.map_det, Matrix.det_fin_three]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, eq_intCast, hM]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    ring
  have hd : ((Algebra.discr ℤ (fun i : Fin 3 => θ ^ (i : ℕ)) : ℤ) : ℤ_[2])
      = ((w₂ - w₁) * (w₃ - w₁) * (w₃ - w₂)) ^ 2 := by
    apply PadicInt.ext
    push_cast
    exact hdet
  have hnorm : ‖((Algebra.discr ℤ (fun i : Fin 3 => θ ^ (i : ℕ)) : ℤ) : ℤ_[2])‖ < 1 := by
    rw [hd, norm_pow, norm_mul, norm_mul]
    have a1 := PadicInt.norm_le_one (w₂ - w₁)
    have a2 := PadicInt.norm_le_one (w₃ - w₁)
    have a3 := PadicInt.norm_le_one (w₃ - w₂)
    have b1 := norm_nonneg (w₂ - w₁)
    have b2 := norm_nonneg (w₃ - w₁)
    have b3 := norm_nonneg (w₃ - w₂)
    have hprod : ‖w₂ - w₁‖ * ‖w₃ - w₁‖ * ‖w₃ - w₂‖ < 1 := by
      rcases pigeon (PadicInt.toZMod w₁) (PadicInt.toZMod w₂) (PadicInt.toZMod w₃) with h | h | h
      · have c := norm_lt_one_of_toZMod_eq h
        nlinarith [mul_nonneg b2 b3, mul_le_one₀ a2 b3 a3]
      · have c := norm_lt_one_of_toZMod_eq h
        nlinarith [mul_nonneg b1 b3, mul_le_one₀ a1 b3 a3, mul_nonneg b1 b2]
      · have c := norm_lt_one_of_toZMod_eq h
        nlinarith [mul_nonneg b1 b2, mul_le_one₀ a1 b2 a2]
    have hnn : 0 ≤ ‖w₂ - w₁‖ * ‖w₃ - w₁‖ * ‖w₃ - w₂‖ := by positivity
    nlinarith
  have h2 := (PadicInt.norm_int_lt_one_iff_dvd _).mp hnorm
  exact_mod_cast h2

end MO239490

open MO239490 NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239490.main) := by
  intro h
  obtain ⟨θ, -, hθ⟩ := h K 2 Nat.prime_two (by exact_mod_cast discr_K_odd)
  exact hθ (by exact_mod_cast two_dvd_discr θ (Module.finrank ℚ K) finrank_K)
