import OMAStatements.S_mo_295243
import Mathlib

/-!
The all-ones vector satisfies `A 1 = k 1`. Applying the adjugate, `det A • 1 = k • (adj A) 1`, so `k ∣ det A`;
a nonzero multiple of `k` has absolute value at least `k`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hv : A.mulVec 1 = (k : ℤ) • (1 : Fin n → ℤ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, hrow i]
  have h1 : (A.adjugate * A).mulVec 1 = A.det • (1 : Fin n → ℤ) := by
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul] at h1
  have h2 := congrFun h1 ⟨0, hn⟩
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h2
  have hdvd : (k : ℤ) ∣ A.det := ⟨_, h2.symm⟩
  exact ⟨hdvd, fun hne => Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hdvd)⟩
