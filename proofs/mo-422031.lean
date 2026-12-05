import OMAStatements.S_mo_422031
import Mathlib

/-!
Take `g = !![1,1;0,1]` in `SL₂(𝔽₂)`. The only unit of `𝔽₂` is `1`, so `S(𝔽₂) = {1}` and `g`
commutes with it. Over the algebraic closure `K` (infinite), pick `t ∉ {0, 1}`; the `(0,1)` entries
of `g * diag t` and `diag t * g` are `t⁻¹` and `t`, and `t⁻¹ = t` would give `(t - 1)^2 = 0` in
characteristic `2`, so `g` does not centralise `S(K)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  intro h
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩
  have hR : g ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) |
      ∀ s ∈ OMA.S_mo_422031.Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have all1 : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
    have t1 : t = 1 := all1 t
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht, t1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_422031.diag]
    rw [hs1, one_mul, mul_one]
  have hg : g ∈ OMA.S_mo_422031.ZGSk := by rw [h]; exact hR
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset OMA.S_mo_422031.K)
  have t0 : t ≠ 0 := fun e => ht (by simp [e])
  have t1 : t ≠ 1 := fun e => ht (by simp [e])
  have e := congrFun (congrFun (hg (Units.mk0 t t0)) 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_mo_422031.diag, g] at e
  have h2 : (2 : OMA.S_mo_422031.K) = 0 := by
    have : CharP OMA.S_mo_422031.K 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) OMA.S_mo_422031.K).injective 2
    exact CharTwo.two_eq_zero
  have htt : t * t = 1 := by
    have := mul_inv_cancel₀ t0
    rw [e] at this
    exact this
  have hsq : (t - 1) ^ 2 = 0 := by linear_combination htt + (1 - t) * h2
  exact t1 (sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq))
