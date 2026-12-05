import OMAStatements.S_mo_383283
import Mathlib

/-!
Forward inclusion: compose the interpolating functions with the subtype inclusions.
Backward inclusion: compose the interpolating functions with the projections P and Q,
corestricted to X and to the preimage of X; P fixes x and intertwines with Q on the boundary.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383283.main := by
  intro E F _ _ _ _ _ _ i _ X P Q hP hPfix hPQ θ _ _
  apply Set.Subset.antisymm
  · rintro _ ⟨x', ⟨f, g, hfc, hfd, ⟨C, hC, hfb⟩, hgc, ⟨C', hC', hgb⟩, hbd, hf0, hg0, hfθ⟩, rfl⟩
    have h1 := (continuous_subtype_val.tendsto (0 : ↥X)).comp hf0
    rw [Submodule.coe_zero] at h1
    have h2 := (continuous_subtype_val.tendsto (0 : ↥(X.comap i.toLinearMap))).comp hg0
    rw [Submodule.coe_zero] at h2
    exact ⟨x'.property, fun z => ((f z : ↥X) : E), fun t => ((g t : ↥(X.comap i.toLinearMap)) : F),
      continuous_subtype_val.comp_continuousOn hfc,
      X.subtypeL.differentiable.comp_differentiableOn hfd,
      ⟨C, hC, fun z hz => hfb z hz⟩, continuous_subtype_val.comp hgc, ⟨C', hC', fun t => hgb t⟩,
      fun t => congrArg Subtype.val (hbd t), h1, h2, congrArg Subtype.val hfθ⟩
  · rintro x ⟨hx, f, g, hfc, hfd, ⟨C, hC, hfb⟩, hgc, ⟨C', hC', hgb⟩, hbd, hf0, hg0, hfθ⟩
    obtain ⟨Pc, hPc⟩ : ∃ Pc : E →L[ℂ] ↥X, ∀ e, (Pc e : E) = P e :=
      ⟨P.codRestrict X hP, fun _ => rfl⟩
    obtain ⟨Qc, hQc⟩ : ∃ Qc : F →L[ℂ] ↥(X.comap i.toLinearMap), ∀ y, (Qc y : F) = Q y :=
      ⟨Q.codRestrict _ (fun y => by show i (Q y) ∈ X; rw [← hPQ]; exact hP _), fun _ => rfl⟩
    have h1 := (Pc.continuous.tendsto 0).comp hf0
    rw [map_zero] at h1
    have h2 := (Qc.continuous.tendsto 0).comp hg0
    rw [map_zero] at h2
    refine ⟨⟨x, hx⟩, ⟨fun z => Pc (f z), fun t => Qc (g t), Pc.continuous.comp_continuousOn hfc,
      Pc.differentiable.comp_differentiableOn hfd,
      ⟨‖Pc‖ * C, mul_nonneg Pc.opNorm_nonneg hC, fun z hz =>
        (Pc.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfb z hz) Pc.opNorm_nonneg)⟩,
      Qc.continuous.comp hgc,
      ⟨‖Qc‖ * C', mul_nonneg Qc.opNorm_nonneg hC', fun t =>
        (Qc.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hgb t) Qc.opNorm_nonneg)⟩,
      fun t => ?_, h1, h2, ?_⟩, rfl⟩
    · apply Subtype.ext
      show (Pc (f (1 + t * Complex.I)) : E) = i (Qc (g t) : F)
      rw [hPc, hQc, hbd t, hPQ]
    · apply Subtype.ext
      show (Pc (f θ) : E) = x
      rw [hPc, hfθ, hPfix x hx]
