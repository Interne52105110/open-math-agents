import OMAStatements.S_mo_208205
import Mathlib

/-!
Permute coordinates by left translation. Send each basis vector to the corresponding translate and split using the identity coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  intro G L _ _ _ _ r b
  classical
  let P := G × Fin r → ℤ
  let act : DistribMulAction G P := {
    smul := fun g x p => x (g⁻¹ * p.1, p.2)
    one_smul := by
      intro x
      funext p
      change x ((1 : G)⁻¹ * p.1, p.2) = x p
      rw [inv_one, one_mul]
    mul_smul := by
      intro g h x
      funext p
      change x ((g * h)⁻¹ * p.1, p.2) = x (h⁻¹ * (g⁻¹ * p.1), p.2)
      rw [mul_inv_rev, mul_assoc]
    smul_zero := fun _ => rfl
    smul_add := fun _ _ _ => rfl }
  let e := Pi.basisFun ℤ (G × Fin r)
  let φ : P →ₗ[ℤ] L := e.constr ℤ fun p => p.1 • b p.2
  have he (g : G) (p : G × Fin r) : g • (e p : P) = e (g * p.1, p.2) := by
    funext q
    change e p (g⁻¹ * q.1, q.2) = e (g * p.1, p.2) q
    simp [e, Pi.basisFun_apply, Pi.single_apply, Prod.ext_iff, inv_mul_eq_iff_eq_mul]
  have hφ (p : G × Fin r) : φ (e p) = p.1 • b p.2 := e.constr_basis ℤ _ _
  refine ⟨P, inferInstance, act, e, φ, he, ?_, ?_⟩
  · intro g x
    let u : P →+ P := ⟨⟨fun y => g • y, smul_zero g⟩, smul_add g⟩
    let v : L →+ L := ⟨⟨fun y => g • y, smul_zero g⟩, smul_add g⟩
    have eq : φ.comp u.toIntLinearMap = v.toIntLinearMap.comp φ := by
      apply e.ext
      intro p
      change φ (g • (e p : P)) = g • φ (e p)
      rw [he, hφ, hφ, mul_smul]
    exact DFunLike.congr_fun eq x
  · let s : L →ₗ[ℤ] P := b.constr ℤ fun i => e (1, i)
    have eq : φ.comp s = LinearMap.id := by
      apply b.ext
      intro i
      simp [s, hφ]
    exact fun x => ⟨s x, DFunLike.congr_fun eq x⟩
