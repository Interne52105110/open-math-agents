import OMAStatements.S_mo_255679
import Mathlib

/-!
Take R = ℝ and the two real embeddings of ℚ(√2), sending ω to √2 and to -√2. Their product map
gives a ring map g from K ⊗ K to ℝ with g (ω ⊗ 1) = √2 and g (1 ⊗ ω) = -√2. On the point
(2, √3) of the chart, the second coordinates of the two pullbacks are √2 √3 and -√2 √3, which differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255679.main := by
  intro h
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : OMA.S_mo_255679.K →ₐ[ℚ] ℝ, σ OMA.S_mo_255679.root = Real.sqrt 2 :=
    ⟨QuadraticAlgebra.lift ⟨Real.sqrt 2, by rw [hs2]; norm_num⟩,
      by simp [OMA.S_mo_255679.root]⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ : OMA.S_mo_255679.K →ₐ[ℚ] ℝ, σ OMA.S_mo_255679.root = -Real.sqrt 2 :=
    ⟨QuadraticAlgebra.lift ⟨-Real.sqrt 2, by rw [neg_mul_neg, hs2]; norm_num⟩,
      by simp [OMA.S_mo_255679.root]⟩
  let g : OMA.S_mo_255679.T →+* ℝ := (Algebra.TensorProduct.productMap σ₁ σ₂).toRingHom
  have e1 : (g.comp OMA.S_mo_255679.incl₁.toRingHom) OMA.S_mo_255679.root = Real.sqrt 2 := by
    simp [g, OMA.S_mo_255679.incl₁, hσ₁]
  have e2 : (g.comp OMA.S_mo_255679.incl₂.toRingHom) OMA.S_mo_255679.root = -Real.sqrt 2 := by
    simp [g, OMA.S_mo_255679.incl₂, hσ₂]
  have hp : (2:ℝ) ^ 3 - 2 = 2 * Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have e : (g.comp OMA.S_mo_255679.incl₁.toRingHom) OMA.S_mo_255679.root * Real.sqrt 3 =
      (g.comp OMA.S_mo_255679.incl₂.toRingHom) OMA.S_mo_255679.root * Real.sqrt 3 :=
    congrArg (fun c => c.1.2) (h ℝ g ⟨(2, Real.sqrt 3), hp⟩)
  rw [e1, e2] at e
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith [mul_pos h2 h3]
