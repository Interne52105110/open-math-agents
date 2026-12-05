import OMAStatements.S_mo_378576
import Mathlib

/-!
Properness: the map q ↦ (translate q.1 q.2, q.2) has the continuous left inverse
((a, b), p) ↦ (a - p.1, p), so it is a closed embedding, hence proper.
Take ε p = (1 + p.1 ^ 2)⁻¹. An invariant f with |f| < ε satisfies |f p| < (1 + s ^ 2)⁻¹ for every s
(translate p so that its first coordinate is s); with s = |f p|⁻¹ this forces f p = 0. So f = 0, all
its derivatives vanish, and at the critical point 0 the vector (0, 1) lies in the Hessian radical
without being horizontal, contradicting OrbitMorse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  refine ⟨?_, fun p => (1 + p.1 ^ 2)⁻¹, ?_, fun p => by positivity, ?_⟩
  · refine (Function.LeftInverse.isClosedEmbedding
      (f := fun r : (ℝ × ℝ) × (ℝ × ℝ) => (r.1.1 - r.2.1, r.2)) ?_ (by fun_prop) ?_).isProperMap
    · intro q
      simp [OMA.S_mo_378576.translate]
    · unfold OMA.S_mo_378576.translate
      fun_prop
  · exact (continuous_const.add (continuous_fst.pow 2)).inv₀
      (fun p => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg p.1)).ne')
  · rintro ⟨f, -, hinv, hM, hb⟩
    have hf0 : f = fun _ => 0 := by
      funext p
      by_contra hp
      have hc : 0 < |f p| := abs_pos.2 hp
      have h1 := hb (OMA.S_mo_378576.translate (|f p|⁻¹ - p.1) p)
      rw [hinv] at h1
      simp only [OMA.S_mo_378576.translate, sub_add_cancel] at h1
      have hs : 0 < |f p|⁻¹ := inv_pos.2 hc
      have h2 : (1 + (|f p|⁻¹) ^ 2)⁻¹ ≤ (|f p|⁻¹)⁻¹ :=
        inv_anti₀ hs (by nlinarith [sq_nonneg (|f p|⁻¹ - 1)])
      rw [inv_inv] at h2
      linarith
    subst hf0
    have := (hM 0 (by simp) (0, 1)).mp (fun w => by simp)
    exact one_ne_zero this
