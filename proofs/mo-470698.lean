import OMAStatements.S_mo_470698
import Mathlib

/-!
Expand the determinant over permutations and reindex each summable series.
Sorting distinct exponents leaves a monotone sequence after subtracting the staircase.
-/

open OMA.S_mo_470698 in
theorem OMA.solution : type_of% @OMA.S_mo_470698.main := by
  classical
  constructor
  · intro n c hc x hx f hf
    suffices h : HasSum (fun k => c k * alternant x (fun i => k i + (i.val : ℤ)))
        (f * (Matrix.vandermonde x).det) by
      refine ⟨h, fun hi => ?_⟩
      simpa only [← mul_div_assoc, mul_div_cancel_right₀ f
        (Matrix.det_vandermonde_ne_zero_iff.mpr hi)] using
        h.div_const (Matrix.vandermonde x).det
    let w := fun σ : Equiv.Perm (Fin n) =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, x (σ i) ^ i.val
    have H (σ : Equiv.Perm (Fin n)) :
        HasSum (fun k => c k * (↑(Equiv.Perm.sign σ : ℤ) *
          ∏ i, x (σ i) ^ (k i + (i.val : ℤ)))) (f * w σ) := by
      let e : Equiv.Perm (Fin n → ℤ) :=
        ⟨fun k => k ∘ σ.symm, fun k => k ∘ σ, by intro k; ext; simp,
          by intro k; ext; simp⟩
      convert! ((e.hasSum_iff.mpr hf).mul_right (w σ)) using 1
      funext k
      change _ = c (k ∘ σ.symm) * fourierMonomial x (k ∘ σ.symm) * w σ
      rw [hc, fourierMonomial, ← Equiv.prod_comp σ (fun i => x i ^ (k ∘ σ.symm) i)]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, zpow_add₀ (hx _),
        zpow_natCast, Finset.prod_mul_distrib, w]
      ring
    simp only [alternant, Matrix.det_apply', Matrix.of_apply, Matrix.vandermonde_apply,
      Finset.mul_sum]
    exact hasSum_sum (fun σ _ => H σ)
  · intro n d
    constructor
    · intro hd x
      unfold Function.Injective at hd
      push Not at hd
      obtain ⟨i,j,h,ne⟩ := hd
      exact Matrix.det_zero_of_column_eq ne (fun k => by simp [h])
    intro hd
    let τ := Tuple.sort d
    have ht : StrictMono (d ∘ τ) :=
      (Tuple.monotone_sort d).strictMono_of_injective (hd.comp τ.injective)
    let r := fun i : Fin n => d (τ i) - (i.val : ℤ)
    have hr : Monotone r := by
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        apply Fin.monotone_iff_le_succ.mpr
        intro i
        have h : d (τ i.castSucc) < d (τ i.succ) := ht Fin.castSucc_lt_succ
        simp only [r, Fin.val_castSucc, Fin.val_succ]
        omega
    obtain ⟨m, hm⟩ := (Set.finite_range r).bddBelow
    let p := fun i => (r i - m).toNat
    have he (i : Fin n) : d i = m + (p (τ.symm i) : ℤ) + ((τ.symm i).val : ℤ) := by
      have h : m ≤ r (τ.symm i) := hm (Set.mem_range_self _)
      unfold p
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
      simp only [r, Equiv.apply_symm_apply]
      ring
    refine ⟨m, p, τ.symm, fun ⦃i j⦄ hij => Int.toNat_le_toNat (sub_le_sub (hr hij) (le_refl m)),
      he, ?_⟩
    intro x hx _
    let A := Matrix.of fun i j : Fin n => x i ^ ((p j : ℤ) + (j.val : ℤ))
    have ha : alternant x d =
        (∏ i, x i ^ m) * (A.submatrix id τ.symm).det := by
      rw [← Matrix.det_mul_column (fun i => x i ^ m)]
      unfold alternant
      congr 1
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, A]
      rw [he j, add_assoc, zpow_add₀ (hx i)]
    rw [ha, Matrix.det_permute', ← Finset.prod_zpow]
    unfold schur alternant
    unfold A
    ring
