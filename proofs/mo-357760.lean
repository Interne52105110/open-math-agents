import OMAStatements.S_mo_357760
import Mathlib

/-!
A continuous seminorm is bounded on every von Neumann bounded set (lemma `L`).
Part 1 uses the gauge seminorm family of the locally convex space `F`.
Part 2 takes `q` the norm and `ω r` the supremum of `p ∘ f` on `U ∩ closedBall 0 r`.
Part 3 uses `f x = |x (⌊|x 0|⌋₊ + 1)|`: a continuous seminorm on `ℕ → ℝ` kills all
but finitely many basis vectors, which breaks the control.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357760.main := by
  have L : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (q : Seminorm ℝ E),
      Continuous q → ∀ s : Set E, Bornology.IsVonNBounded ℝ s → ∃ R : ℝ, ∀ x ∈ s, q x ≤ R := by
    intro E _ _ _ q hq s hs
    have hV : {x : E | q x < 1} ∈ nhds (0 : E) :=
      (isOpen_Iio.preimage hq).mem_nhds (by simp)
    obtain ⟨r, hr, hsub⟩ := (hs hV).exists_pos
    refine ⟨r, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ :=
      Set.mem_smul_set.mp (hsub r (by rw [Real.norm_eq_abs, abs_of_pos hr]) hx)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
    have : q v < 1 := hv
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ U f hf s hsU hs
    have hW := with_gaugeSeminormFamily (𝕜 := ℝ) (E := F)
    rw [hW.image_isVonNBounded_iff_seminorm_bounded]
    intro i
    obtain ⟨q, ω, hq, hmono, hnn, hpq⟩ := hf _ (hW.continuous_seminorm i)
    obtain ⟨R, hR⟩ := L E q hq s hs
    refine ⟨ω R + 1, by linarith [hnn R], fun x hx => ?_⟩
    have h1 := hpq x (hsU hx)
    have h2 := hmono (hR x hx)
    linarith
  · intro E F _ _ _ _ _ U f hf p hp
    have hbdd : ∀ r : ℝ, BddAbove ((fun x => p (f x)) '' (U ∩ Metric.closedBall 0 r)) := by
      intro r
      have hb := hf _ Set.inter_subset_left
        ((NormedSpace.isVonNBounded_closedBall ℝ E r).subset Set.inter_subset_right)
      obtain ⟨R, hR⟩ := L F p hp _ hb
      refine ⟨R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hR _ ⟨x, hx, rfl⟩
    refine ⟨normSeminorm ℝ E, fun r => sSup ((fun x => p (f x)) '' (U ∩ Metric.closedBall 0 r)),
      continuous_norm, ?_, ?_, ?_⟩
    · intro r r' hrr'
      apply Real.sSup_le
      · rintro _ ⟨x, ⟨hxU, hxr⟩, rfl⟩
        exact le_csSup (hbdd r') ⟨x, ⟨hxU, Metric.closedBall_subset_closedBall hrr' hxr⟩, rfl⟩
      · exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact apply_nonneg _ _)
    · intro r
      exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact apply_nonneg _ _)
    · intro x hx
      exact le_csSup (hbdd ‖x‖) ⟨x, ⟨hx, mem_closedBall_zero_iff.mpr le_rfl⟩, rfl⟩
  · refine ⟨fun x => |x (⌊|x 0|⌋₊ + 1)|, ?_, ?_⟩
    · intro s _ hs
      have hM : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ s, |x i| ≤ M := by
        intro i
        exact L (ℕ → ℝ) ((normSeminorm ℝ ℝ).comp (LinearMap.proj (R := ℝ) i))
          (show Continuous (fun x : ℕ → ℝ => ‖x i‖) from (continuous_apply i).norm) s hs
      choose M hM using hM
      rw [NormedSpace.isVonNBounded_iff']
      refine ⟨∑ j ∈ Finset.range (⌊M 0⌋₊ + 2), |M j|, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      show ‖|x (⌊|x 0|⌋₊ + 1)|‖ ≤ _
      rw [Real.norm_eq_abs, abs_abs]
      have h0 : ⌊|x 0|⌋₊ ≤ ⌊M 0⌋₊ := Nat.floor_le_floor (hM 0 x hx)
      calc |x (⌊|x 0|⌋₊ + 1)| ≤ M (⌊|x 0|⌋₊ + 1) := hM _ x hx
        _ ≤ |M (⌊|x 0|⌋₊ + 1)| := le_abs_self _
        _ ≤ ∑ j ∈ Finset.range (⌊M 0⌋₊ + 2), |M j| :=
          Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
            (Finset.mem_range.mpr (by omega))
    · intro hc
      obtain ⟨q, ω, hq, hmono, hnn, h⟩ := hc (normSeminorm ℝ ℝ) continuous_norm
      have hV : {x : ℕ → ℝ | q x < 1} ∈ nhds (0 : ℕ → ℝ) :=
        (isOpen_Iio.preimage hq).mem_nhds (by simp)
      rw [nhds_pi, Filter.mem_pi'] at hV
      obtain ⟨I, t, ht, hsub⟩ := hV
      have hz : ∀ k, k ∉ I → q (Pi.single k (1 : ℝ)) = 0 := by
        intro k hk
        by_contra hne
        have hpos : 0 < q (Pi.single k (1 : ℝ)) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
        have hmem : (q (Pi.single k (1 : ℝ)))⁻¹ • Pi.single k (1 : ℝ) ∈ Set.pi (↑I) t := by
          intro i hi
          have hik : i ≠ k := fun h => hk (Finset.mem_coe.mp (h ▸ hi))
          rw [Pi.smul_apply, Pi.single_eq_of_ne hik, smul_zero]
          exact mem_of_mem_nhds (ht i)
        have h2 : q ((q (Pi.single k (1 : ℝ)))⁻¹ • Pi.single k (1 : ℝ)) < 1 := hsub hmem
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne'] at h2
        exact lt_irrefl _ h2
      obtain ⟨N, hN⟩ : ∃ N : ℕ, N + 1 ∉ I := ⟨I.sup id, fun hm => by
        have : I.sup id + 1 ≤ I.sup id := Finset.le_sup (f := id) hm
        omega⟩
      obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ ω (q (Pi.single 0 (N : ℝ))) < c :=
        ⟨ω (q (Pi.single 0 (N : ℝ))) + 1, by linarith [hnn (q (Pi.single 0 (N : ℝ)))],
          by linarith⟩
      obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ,
          x = Pi.single 0 (N : ℝ) + c • Pi.single (N + 1) (1 : ℝ) := ⟨_, rfl⟩
      have hx : ‖|x (⌊|x 0|⌋₊ + 1)|‖ ≤ ω (q x) := h _ (Set.mem_univ _)
      have h0 : x 0 = N := by
        rw [hxdef, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (show (0 : ℕ) ≠ N + 1 by omega), smul_zero, add_zero]
      have h1 : x (N + 1) = c := by
        rw [hxdef, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (show N + 1 ≠ 0 by omega), smul_eq_mul, mul_one, zero_add]
      rw [h0, Nat.abs_cast, Nat.floor_natCast, h1, Real.norm_eq_abs, abs_abs,
        abs_of_pos hc1] at hx
      have hqx : q x ≤ q (Pi.single 0 (N : ℝ)) := by
        have := map_add_le_add q (Pi.single 0 (N : ℝ)) (c • Pi.single (N + 1) (1 : ℝ))
        rw [← hxdef] at this
        rw [map_smul_eq_mul, hz (N + 1) hN, mul_zero, add_zero] at this
        exact this
      have := hmono hqx
      linarith
