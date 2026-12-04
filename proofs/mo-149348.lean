import OMAStatements.S_mo_149348
import Mathlib

/-!
The counit axiom gives `E * u = u` where `E i j = ε (u i j) • 1`, hence `E = E * u * uᴴ = 1`.
The antipode axiom gives `(u.map S) * u = E = 1`, hence `u.map S = (u.map S) * u * uᴴ = uᴴ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149348.main := by
  intro A n _ _ _ _ _ u hΔ _ h3
  have step1 : ∀ i j, ∑ k, Coalgebra.counit (R := ℂ) (u i k) • u k j = u i j := by
    intro i j
    have h := Coalgebra.rTensor_counit_comul (R := ℂ) (u i j)
    rw [hΔ, map_sum] at h
    simp only [LinearMap.rTensor_tmul] at h
    have h' := congrArg (TensorProduct.lid ℂ A) h
    rw [map_sum] at h'
    simpa only [TensorProduct.lid_tmul, one_smul] using h'
  have step2 : ∀ i j, ∑ k, HopfAlgebra.antipode ℂ (u i k) * u k j =
      algebraMap ℂ A (Coalgebra.counit (R := ℂ) (u i j)) := by
    intro i j
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) (u i j)
    rw [hΔ, map_sum, map_sum] at h
    simpa only [LinearMap.rTensor_tmul, LinearMap.mul'_apply] using h
  let E : Matrix n n A := fun i j => algebraMap ℂ A (Coalgebra.counit (R := ℂ) (u i j))
  have hEu : E * u = u := by
    ext i j
    rw [Matrix.mul_apply, ← step1 i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def]
  have hE : E = 1 := by
    calc E = E * (u * Matrix.conjTranspose u) := by rw [h3, Matrix.mul_one]
      _ = (E * u) * Matrix.conjTranspose u := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hEu, h3]
  have hSu : u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * u = 1 := by
    rw [← hE]
    ext i j
    rw [Matrix.mul_apply]
    exact step2 i j
  calc u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x)
        = u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) *
            (u * Matrix.conjTranspose u) := by rw [h3, Matrix.mul_one]
    _ = (u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * u) *
            Matrix.conjTranspose u := by rw [Matrix.mul_assoc]
    _ = Matrix.conjTranspose u := by rw [hSu, Matrix.one_mul]
