import OMAStatements.S_mo_196022
import Mathlib

/-!
Replace each basis element of the extension by a separate variable.
The resulting determinant specializes to the original nonzero determinant,
so some specialization over the infinite base field is nonzero too.
Applying a linear functional entrywise preserves every intertwining relation.
-/

open OMA.S_mo_196022 in
theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  classical
  rintro k K G _ _ _ _ _ n ρ₁ ρ₂ ⟨P, hu, hp⟩
  let ι := Module.Basis.ofVectorSpaceIndex k K
  let b : Module.Basis ι k K := Module.Basis.ofVectorSpace k K
  let L : K →ₗ[k] MvPolynomial ι k := b.constr k MvPolynomial.X
  let M := P.map L
  let e : MvPolynomial ι k →ₐ[k] K := MvPolynomial.aeval b
  have he : e.toLinearMap.comp L = LinearMap.id := by
    apply b.ext
    intro i
    change e (L (b i)) = b i
    unfold L e
    rw [Module.Basis.constr_basis, MvPolynomial.aeval_X]
  have hm : e.mapMatrix M = P := by
    ext i j
    exact DFunLike.congr_fun he (P i j)
  have hn : M.det ≠ 0 := by
    intro hz
    apply hu.ne_zero
    rw [← hm, ← e.map_det, hz, map_zero]
  have hex : ∃ x : ι → k, MvPolynomial.eval x M.det ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
    intro x _
    rw [h, map_zero]
  obtain ⟨x, hx⟩ := hex
  let f : K →ₗ[k] k := (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] k).toLinearMap.comp L
  refine ⟨P.map f, isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · rw [RingHom.map_det] at hx
    exact hx
  · intro g
    ext i j
    have h := congrArg f (congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) (hp g))
    have hr (a : K) (c : k) : f (a * algebraMap k K c) = f a * c := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hl (c : k) (a : K) : f (algebraMap k K c * a) = c * f a := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, hr, hl] using h
