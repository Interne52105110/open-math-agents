import OMAStatements.S_mo_107984
import Mathlib

/-!
A fixed vector forces trace two by the characteristic polynomial.
Unitarity then makes the squared Frobenius norm of the difference from identity zero.
For the reflection, the first coordinate parametrizes the entire fixed space.
-/

open Module in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_107984.main := by
  have H (g : Matrix (Fin 2) (Fin 2) ℂ) (hu : g.conjTranspose * g = 1)
      (hd : g.det = 1) (hv : ∃ v, v ≠ 0 ∧ g.mulVec v = v) : g = 1 := by
    obtain ⟨v,hv,he⟩ := hv
    have hz : (g - 1).det = 0 := by
      by_contra hn
      apply hv
      apply Matrix.mulVec_injective_of_det_ne_zero hn
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, sub_self, Matrix.mulVec_zero]
    have ht : g.trace = 2 := by
      rw [Matrix.trace_fin_two]
      rw [Matrix.det_fin_two] at hd
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply,
        ↓reduceIte, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, sub_zero] at hz
      linear_combination hd - hz
    apply sub_eq_zero.mp
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, hu,
      mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_conjTranspose, ht, Matrix.trace_one]
    norm_num
  refine ⟨H, ?_, ?_⟩
  · intro S hs V
    by_cases h : ∀ g ∈ S, g = 1
    · right
      have e : V = ⊤ := by
        apply top_unique
        intro v _ g hg
        rw [h g hg, Matrix.one_mulVec]
      rw [e, finrank_top]
      simp
    · left
      push Not at h
      obtain ⟨g,hg,hn⟩ := h
      have e : V = ⊥ := by
        apply bot_unique
        intro v hv
        change v = 0
        by_contra hne
        exact hn (H g (hs g hg).1 (hs g hg).2 ⟨v, hne, hv g hg⟩)
      rw [e, finrank_bot]
  · intro J
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.diagonal_apply, Matrix.one_apply]
    · intro W
      let F : W →ₗ[ℝ] ℝ :=
        { toFun := fun v => v.val 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hz (v : W) : v.val 1 = 0 := by
        have h : J.mulVec v.val = v.val := v.property
        have e := congrFun h 1
        simp [J, Matrix.mulVec_diagonal] at e
        linarith
      have hb : Function.Bijective F := by
        constructor
        · intro u v h
          apply Subtype.ext
          funext i
          fin_cases i
          · exact h
          · exact (hz u).trans (hz v).symm
        · intro x
          refine ⟨⟨![x, 0], ?_⟩, rfl⟩
          change J.mulVec ![x, 0] = ![x, 0]
          funext i
          fin_cases i <;> simp [J, Matrix.mulVec_diagonal]
      rw [(LinearEquiv.ofBijective F hb).finrank_eq, Module.finrank_self]
