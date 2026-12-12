import OMAStatements.S_mo_457905
import Mathlib

/-!
Everything is elementary linear algebra. `J` with `J ∘ J = -id` is bijective (inverse `-J`),
has no real eigenvector (`(c^2 + 1) v = 0`), and cannot exist in odd dimension since
`det(J)^2 = det(-id) = -1`. The Nijenhuis identities follow by expanding with bilinearity,
skew-symmetry of the bracket (from `[x, x] = 0`) and `J^2 = -1`. Part 4 uses the geometric
sum bound and `∑_{k<N} 1 = N`.
-/

open OMA.S_mo_457905 in
theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  have linNeg : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f : V → V),
      IsLinearEndo f → ∀ z, f (-z) = -f z := by
    intro V _ _ f hf z
    have h := hf.2 (-1) z
    rw [neg_one_smul, neg_one_smul] at h
    exact h
  have linZero : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f : V → V),
      IsLinearEndo f → f 0 = 0 := by
    intro V _ _ f hf
    simpa using hf.2 0 0
  have linSub : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f : V → V),
      IsLinearEndo f → ∀ a b, f (a - b) = f a - f b := by
    intro V _ _ f hf a b
    rw [sub_eq_add_neg, hf.1, linNeg V f hf, ← sub_eq_add_neg]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro V _ _ J hJ
    have hJJ := hJ.2
    have hneg := linNeg V J hJ.1
    refine ⟨⟨fun x y hxy => ?_, fun y => ⟨-J y, by rw [hneg, hJJ, neg_neg]⟩⟩,
      fun x => ⟨by rw [hneg, hJJ, neg_neg], by rw [hJJ, neg_neg]⟩, fun c v h => ?_⟩
    · have h2 := congrArg J hxy
      rw [hJJ, hJJ] at h2
      exact neg_inj.mp h2
    · have h1 : (c * c + 1) • v = 0 := by
        rw [add_smul, one_smul, mul_smul, ← h, ← hJ.1.2, ← h, hJJ, neg_add_cancel]
      exact (smul_eq_zero.mp h1).resolve_left (ne_of_gt (by nlinarith [mul_self_nonneg c]))
  · intro k J hJ
    let L : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
      { toFun := J, map_add' := hJ.1.1, map_smul' := hJ.1.2 }
    have hLL : L ∘ₗ L = -LinearMap.id := LinearMap.ext fun x => hJ.2 x
    have h := congrArg LinearMap.det hLL
    rw [LinearMap.det_comp, ← neg_one_smul ℝ (LinearMap.id), LinearMap.det_smul,
      LinearMap.det_id, Module.finrank_fin_fun] at h
    have hodd : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd] at h
    nlinarith [mul_self_nonneg (LinearMap.det L)]
  · intro V _ _ br J hbr hJ
    obtain ⟨hb1, hb2, hb3, hb4, halt, _⟩ := hbr
    have hJJ := hJ.2
    have hJneg := linNeg V J hJ.1
    have hJ0 := linZero V J hJ.1
    have hJsub := linSub V J hJ.1
    have hJadd := hJ.1.1
    have hJsmul := hJ.1.2
    have hsk : ∀ a b, br b a = -br a b := by
      intro a b
      have h := halt (a + b)
      rw [hb1, hb3, hb3, halt a, halt b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    have hbneg1 : ∀ a b, br (-a) b = -br a b := by
      intro a b
      have h := hb2 (-1) a b
      rw [neg_one_smul, neg_one_smul] at h
      exact h
    have hbneg2 : ∀ a b, br a (-b) = -br a b := by
      intro a b
      have h := hb4 (-1) a b
      rw [neg_one_smul, neg_one_smul] at h
      exact h
    have g1 : ∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x := by
      intro x y
      unfold nijenhuis
      rw [hsk (J x) (J y), hsk x (J y), hsk (J x) y, hsk x y, hJneg, hJneg]
      abel
    have g2 : ∀ x : V, nijenhuis br J x x = 0 := by
      intro x
      have h := g1 x x
      have h2 : (2 : ℝ) • nijenhuis br J x x = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have g3 : ∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y) := by
      intro x y
      simp only [nijenhuis, hJJ, hbneg1, hJneg, hJsub]
      abel
    have g4 : ∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y) := by
      intro x y
      simp only [nijenhuis, hJJ, hbneg2, hJneg, hJsub]
      abel
    have hNadd : ∀ x y z : V, nijenhuis br J x (y + z) = nijenhuis br J x y + nijenhuis br J x z := by
      intro x y z
      simp only [nijenhuis, hJadd, hb3]
      abel
    have hNsmul : ∀ x y : V, ∀ c : ℝ, nijenhuis br J x (c • y) = c • nijenhuis br J x y := by
      intro x y c
      simp only [nijenhuis, hJsmul, hb4, smul_sub]
    refine ⟨g1, g2, g3, g4, fun x a b => ?_⟩
    rw [hNadd, hNsmul, hNsmul, g4, g2, hJ0, neg_zero, smul_zero, smul_zero, add_zero]
  · intro V _ _ br J _ hJ x y
    simp only [complexBracketParts, nijenhuis, hJ.1.1]
    abel
  · intro V _ _ J hJ
    have hJ0 := linZero V J hJ.1
    refine ⟨fun u v => ?_, fun A Ainv hA hAi h1 h2 => ?_⟩
    · simp only [diffNijenhuis, sub_self, hJ0]
    · have hAneg := linNeg V A hA
      refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun x => ?_⟩
      · simp only [hAi.1, hJ.1.1, hA.1]
      · simp only [hAi.2, hJ.1.2, hA.2]
      · simp only [h2, hJ.2, hAneg, h1]
  · intro r hr0 hr1 N
    unfold schauderPartialSum
    rw [Finset.range_eq_Ico]
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
    simpa using h
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, ?_⟩
    simp only [schauderPartialSum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    exact hN
  · intro n J hJ
    have hED : ∀ u v : Fin n → ℝ, euclDot n (-u) (-v) = euclDot n u v := by
      intro u v
      simp only [euclDot, Pi.neg_apply, neg_mul_neg]
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · unfold symmetrizedDot
      rw [hJ.2, hJ.2, hED, add_comm]
    · unfold symmetrizedDot euclDot
      rw [hJ.2, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by
        simp only [Pi.neg_apply]
        ring
