import OMAStatements.S_mo_428500
import Mathlib

/-!
Key point: in a representation with 0 < |q| < 1 the matrix a is invertible. Otherwise take v with
a v = 0; then (b c) v = v, and the vectors d^k v are eigenvectors of b c with the pairwise distinct
eigenvalues (q^2)^k (they stay nonzero since a d = 1 - q^2 b c), impossible in finite dimension.
Then d = a⁻¹ (1 - q^2 b c) is determined by a, b, c, which gives the equivalence, and a similarity
of the data a, b, c automatically intertwines the d's (cancel the invertible a on the left).
-/

open OMA.S_mo_428500 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  intro r hr0 hr1 n q
  have hq : q = (r : ℂ) := rfl
  have hqn : ‖q‖ = |r| := by rw [hq, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |r| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg r) hr1 two_ne_zero
  have hpow : ∀ k : ℕ, (q ^ 2) ^ (k + 1) ≠ 1 := by
    intro k h
    have h2 := congrArg norm h
    rw [norm_pow, norm_pow, hqn, norm_one] at h2
    have h4 := pow_lt_one₀ (sq_nonneg |r|) h3 (Nat.succ_ne_zero k)
    exact h4.ne h2
  have hinj : Function.Injective (fun k : ℕ => (q ^ 2) ^ k) := by
    intro i j h
    have h2 := congrArg norm h
    simp only [norm_pow, hqn] at h2
    exact pow_right_injective₀ (pow_pos hr0 2) (ne_of_lt h3) h2
  have key : ∀ x : Rep q n, IsUnit x.a := by
    intro x
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdN : x.b * x.c * x.d = q ^ 2 • (x.d * (x.b * x.c)) := by
      rw [mul_assoc, x.cd, mul_smul_comm, ← mul_assoc x.b x.d x.c, x.bd, smul_mul_assoc,
        smul_smul, mul_assoc x.d, sq]
    have hv1 : (x.b * x.c) *ᵥ v = v := by
      have h := congrArg (fun w => x.d *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, x.da, Matrix.mulVec_zero, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at h
      exact h.symm
    have hstep : ∀ k : ℕ, (x.b * x.c) *ᵥ (x.d ^ k *ᵥ v) = (q ^ 2) ^ k • (x.d ^ k *ᵥ v) ∧
        x.d ^ k *ᵥ v ≠ 0 := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, one_smul]
        exact ⟨hv1, hv0⟩
      | succ k ih =>
        have hs : x.d ^ (k + 1) *ᵥ v = x.d *ᵥ (x.d ^ k *ᵥ v) := by
          rw [pow_succ', Matrix.mulVec_mulVec]
        rw [hs, pow_succ' (q ^ 2) k]
        generalize x.d ^ k *ᵥ v = w at ih ⊢
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_mulVec, hdN, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih.1,
            Matrix.mulVec_smul, smul_smul]
        · intro h0
          have h : x.a *ᵥ (x.d *ᵥ w) = 0 := by rw [h0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, x.ad, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, ih.1, smul_smul, sub_eq_zero] at h
          have h5 : (1 - q ^ 2 * (q ^ 2) ^ k) • w = 0 := by
            rw [sub_smul, one_smul, ← h, sub_self]
          rcases smul_eq_zero.mp h5 with h6 | h6
          · exact hpow k (by rw [pow_succ']; exact (sub_eq_zero.mp h6).symm)
          · exact ih.2 h6
    have hmem : ∀ k : ℕ, (fun k : ℕ => (q ^ 2) ^ k) k ∈
        {μ : ℂ | Module.End.HasEigenvalue (Matrix.toLin' (x.b * x.c)) μ} := fun k =>
      Module.End.hasEigenvalue_of_hasEigenvector (f := Matrix.toLin' (x.b * x.c))
        (μ := (q ^ 2) ^ k) (x := x.d ^ k *ᵥ v)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact (hstep k).1),
          (hstep k).2⟩
    exact Set.infinite_of_injective_forall_mem hinj hmem
      (Module.End.finite_hasEigenvalue (Matrix.toLin' (x.b * x.c)))
  have hgen : ∀ (A U X M : Mat n), U * A = 1 → A * U = 1 → A * X = q • (X * A) →
      X * M = M * X → X * (U * M) = q • (U * M * X) := by
    intro A U X M hUA hAU hAX hXM
    have h1 : X * U = q • (U * X) := by
      calc X * U = U * (A * X) * U := by rw [← mul_assoc U A X, hUA, one_mul]
        _ = q • (U * X) := by
          rw [hAX, mul_smul_comm, smul_mul_assoc, ← mul_assoc U X A, mul_assoc (U * X) A U, hAU,
            mul_one]
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc U X M, hXM, ← mul_assoc U M X]
  let toF : Rep q n → Data q n := fun x =>
    ⟨(key x).unit, x.b, x.c, x.bc, by rw [IsUnit.unit_spec]; exact x.ab,
      by rw [IsUnit.unit_spec]; exact x.ac⟩
  let invF : Data q n → Rep q n := fun y =>
    have hAN : (y.a : Mat n) * (y.b * y.c) = q ^ 2 • (y.b * y.c * (y.a : Mat n)) := by
      rw [← mul_assoc, y.ab, smul_mul_assoc, mul_assoc y.b (y.a : Mat n) y.c, y.ac, mul_smul_comm,
        smul_smul, ← mul_assoc, sq]
    ⟨y.a, (y.a⁻¹ : (Mat n)ˣ) * (1 - q ^ 2 • (y.b * y.c)), y.b, y.c, y.bc, y.ab, y.ac,
      hgen _ _ _ _ (Units.inv_mul y.a) (Units.mul_inv y.a) y.ab (by
        rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
          mul_assoc y.b y.c y.b, ← y.bc]),
      hgen _ _ _ _ (Units.inv_mul y.a) (Units.mul_inv y.a) y.ac (by
        rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
          ← mul_assoc y.c y.b y.c, ← y.bc]),
      by
        apply (Units.mul_right_inj y.a).mp
        rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, sub_mul, one_mul, mul_sub, mul_one,
          smul_mul_assoc, hAN],
      by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
  have repext : ∀ x y : Rep q n, x.a = y.a → x.d = y.d → x.b = y.b → x.c = y.c → x = y := by
    intro x y h1 h2 h3 h4
    cases x
    cases y
    simp only [Rep.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have dataext : ∀ x y : Data q n, x.a = y.a → x.b = y.b → x.c = y.c → x = y := by
    intro x y h1 h2 h3
    cases x
    cases y
    simp only [Data.mk.injEq]
    exact ⟨h1, h2, h3⟩
  let e : Rep q n ≃ Data q n :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => repext _ _ (IsUnit.unit_spec (key x))
        (by
          show (((key x).unit⁻¹ : (Mat n)ˣ) : Mat n) * (1 - q ^ 2 • (x.b * x.c)) = x.d
          rw [← x.ad, ← mul_assoc, IsUnit.val_inv_mul, one_mul]) rfl rfl
      right_inv := fun y => dataext _ _ (Units.ext (IsUnit.unit_spec _)) rfl rfl }
  have he : ∀ x, ((e x).a : Mat n) = x.a ∧ (e x).b = x.b ∧ (e x).c = x.c :=
    fun x => ⟨IsUnit.unit_spec (key x), rfl, rfl⟩
  refine ⟨e, he, ?_⟩
  intro x y
  rw [(he x).1, (he y).1, (he x).2.1, (he y).2.1, (he x).2.2, (he y).2.2]
  constructor
  · rintro ⟨s, h1, -, h3, h4⟩
    exact ⟨s, h1, h3, h4⟩
  · rintro ⟨s, h1, h3, h4⟩
    refine ⟨s, h1, ?_, h3, h4⟩
    apply (Units.mul_right_inj (key y).unit).mp
    rw [IsUnit.unit_spec]
    calc y.a * ((s : Mat n) * x.d) = (s : Mat n) * (x.a * x.d) := by
          rw [← mul_assoc y.a (s : Mat n) x.d, ← h1, mul_assoc (s : Mat n) x.a x.d]
      _ = (s : Mat n) * (1 - q ^ 2 • (x.b * x.c)) := by rw [x.ad]
      _ = (1 - q ^ 2 • (y.b * y.c)) * (s : Mat n) := by
          rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
            ← mul_assoc (s : Mat n) x.b x.c, h3, mul_assoc y.b (s : Mat n) x.c, h4,
            ← mul_assoc y.b y.c (s : Mat n)]
      _ = y.a * (y.d * (s : Mat n)) := by rw [← y.ad, mul_assoc]
