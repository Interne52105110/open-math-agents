import OMAStatements.S_mo_422909
import Mathlib

/-!
For a Hermitian matrix `A = U D U*` with `D` diagonal of eigenvalues `d`, a combination
`∑ c k • A ^ k` vanishes iff `vandermonde d *ᵥ c = 0`; such a nonzero `c` exists iff the
Vandermonde determinant vanishes, i.e. iff two eigenvalues coincide. On the other hand a
nonzero `c` with `M *ᵥ c = 0` (where `M` stacks the entries of the powers) exists iff all
maximal minors of `M` vanish: one direction is immediate, the other uses the Cauchy-Binet
type expansion of `det (Mᴴ * M)`. The second part follows since both sets coincide.
-/

open Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_422909.main := by
  have part1 : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
      (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
        ∀ r, OMA.S_mo_422909.powerMinor A r = 0 := by
    intro n A hA
    have key3 : ∀ M : Matrix (Fin n × Fin n) (Fin n) ℂ,
        (∃ c ≠ 0, M *ᵥ c = 0) ↔ ∀ r : Fin n → Fin n × Fin n, (M.submatrix r id).det = 0 := by
      intro M
      constructor
      · rintro ⟨c, hc, hMc⟩ r
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, ?_⟩
        funext i
        exact congrFun hMc (r i)
      · intro hall
        have hdet : (Mᴴ * M).det = 0 := by
          rw [Matrix.det_apply']
          simp only [Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
            Fintype.piFinset_univ]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun p _ => ?_
          have e : ∀ σ : Equiv.Perm (Fin n), ∏ i, Mᴴ (σ i) (p i) * M (p i) i
              = (∏ i, (M.submatrix p id)ᴴ (σ i) i) * ∏ i, M (p i) i := fun σ => by
            rw [← Finset.prod_mul_distrib]
            rfl
          simp_rw [e, ← mul_assoc, ← Finset.sum_mul]
          rw [← Matrix.det_apply' ((M.submatrix p id)ᴴ), Matrix.det_conjTranspose, hall p,
            star_zero, zero_mul]
        obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        exact ⟨v, hv, (Matrix.conjTranspose_mul_self_mulVec_eq_zero M v).mp hMv⟩
    obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℂ,
        M = Matrix.of fun (ab : Fin n × Fin n) (j : Fin n) => (A ^ (j : ℕ)) ab.1 ab.2 := ⟨_, rfl⟩
    have hminor : ∀ r, OMA.S_mo_422909.powerMinor A r = (M.submatrix r id).det := by
      intro r
      rw [hMdef]
      rfl
    have hM : ∀ (c : Fin n → ℂ) (ab : Fin n × Fin n),
        (M *ᵥ c) ab = (∑ k : Fin n, c k • A ^ (k : ℕ)) ab.1 ab.2 := by
      intro c ab
      rw [hMdef]
      show ∑ k : Fin n, (A ^ (k : ℕ)) ab.1 ab.2 * c k = _
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    have key2 : ∀ c : Fin n → ℂ, M *ᵥ c = 0 ↔ ∑ k : Fin n, c k • A ^ (k : ℕ) = 0 := by
      intro c
      constructor
      · intro h
        ext a b
        have := hM c (a, b)
        rw [h] at this
        exact this.symm
      · intro h
        funext ab
        rw [hM, h]
        rfl
    have key1 : ∀ c : Fin n → ℂ, ∑ k : Fin n, c k • A ^ (k : ℕ) = 0 ↔
        vandermonde (fun i => (hA.eigenvalues i : ℂ)) *ᵥ c = 0 := by
      intro c
      have hD : ∑ k : Fin n, c k • (diagonal (RCLike.ofReal ∘ hA.eigenvalues) :
          Matrix (Fin n) (Fin n) ℂ) ^ (k : ℕ) =
          diagonal (vandermonde (fun i => (hA.eigenvalues i : ℂ)) *ᵥ c) := by
        ext i j
        rw [Matrix.sum_apply]
        simp_rw [diagonal_pow, Matrix.smul_apply, diagonal_apply]
        split_ifs with hij
        · subst hij
          simp [Matrix.mulVec, dotProduct, vandermonde_apply, mul_comm]
        · simp
      have hA' := hA.spectral_theorem
      have hS : ∑ k : Fin n, c k • A ^ (k : ℕ) = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (vandermonde (fun i => (hA.eigenvalues i : ℂ)) *ᵥ c)) := by
        rw [← hD, map_sum]
        conv_lhs => rw [hA']
        simp_rw [map_smul, map_pow]
      rw [hS, map_eq_zero_iff _ (EquivLike.injective _), diagonal_eq_zero]
    have hd : (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
        (vandermonde (fun i => (hA.eigenvalues i : ℂ))).det = 0 := by
      rw [Matrix.det_vandermonde_eq_zero_iff]
      simp only [Complex.ofReal_inj]
    rw [hd, ← Matrix.exists_mulVec_eq_zero_iff]
    simp only [hminor]
    rw [← key3]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, (key2 c).mpr ((key1 c).mpr h)⟩,
      fun ⟨c, hc, h⟩ => ⟨c, hc, (key1 c).mp ((key2 c).mp h)⟩⟩
  refine ⟨part1, fun n => ?_⟩
  congr 1
  ext p
  constructor
  · rintro ⟨h, hrep⟩
    exact ⟨h, (part1 n _ h).mp hrep⟩
  · rintro ⟨h, hr⟩
    exact ⟨h, (part1 n _ h).mpr hr⟩
