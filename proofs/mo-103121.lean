import OMAStatements.S_mo_103121
import Mathlib

/-!
All three conditions are equivalent to `T h = h * T 1` for every `h`.
For `L` put `w = 1`. For `D`, the little-o condition says that right multiplication by `c`
is a derivative of `f` at `x`, so it equals `T` by uniqueness, and `c = T 1`.
For `C`, the coordinates determine `T (b i) = b i * T 1`, and two linear maps agreeing on a
basis are equal.
-/

open scoped Topology Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT
  dsimp only
  have hL : (∀ v w : A, T (v * w) = v * T w) ↔ ∀ h : A, T h = h * T 1 := by
    constructor
    · intro H h
      have e := H h 1
      rwa [mul_one] at e
    · intro H v w
      rw [H, H w, mul_assoc]
  have hD : (∃ c : A, (fun h ↦ f (x + h) - f x - h * c) =o[𝓝 0] (fun h ↦ h)) ↔
      ∀ h : A, T h = h * T 1 := by
    constructor
    · rintro ⟨c, hc⟩
      have hf : HasFDerivAt f ((ContinuousLinearMap.mul ℝ A).flip c) x := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        exact hc
      have hTc := hT.unique hf
      have e : ∀ y, T y = y * c := fun y => by
        have e' := congrArg (fun F : A →L[ℝ] A => F y) hTc
        exact e'
      intro h
      rw [e h, e 1, one_mul]
    · intro H
      refine ⟨T 1, ?_⟩
      exact (hasFDerivAt_iff_isLittleO_nhds_zero.mp hT).congr_left (fun h => by rw [H h])
  have hC : (∀ i j, (b.repr (T (b i))) j = (b.repr (b i * T 1)) j) ↔ ∀ h : A, T h = h * T 1 := by
    constructor
    · intro H h
      have e : (T : A →ₗ[ℝ] A) = LinearMap.mulRight ℝ (T 1) :=
        b.ext (fun i => b.ext_elem (H i))
      exact LinearMap.congr_fun e h
    · intro H i j
      rw [H (b i)]
  exact ⟨hL.trans hD.symm, hL.trans hC.symm⟩
