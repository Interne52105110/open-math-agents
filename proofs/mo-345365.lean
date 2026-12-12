import OMAStatements.S_mo_345365
import Mathlib

/-!
The raw field `K` becomes a Mathlib field via `Field.ofMinimalAxioms` (with the inverse of zero
redefined to be zero). Since `-1` is not a square, `L = QuadraticAlgebra K (-1) 0` is a field,
and `K × K` is identified with `L` by `E`. Sequences `ℕ → K × K` are identified with power series
over `L` by `Φ`, which turns `addPS`, `mulPS`, `zeroPS`, `onePS`, `tPS` into `+`, `*`, `0`, `1`, `X`.
Every claim of parts 1 to 3 is then checked in the integral domain `L⟦X⟧` (inverses of power
series with nonzero constant term, explicit monic quadratics, the idempotents `(1,0)` and `(0,1)`
for the product ring). Part 4 uses `ZMod 3`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345365.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro K zero one add mul neg inv hAa _ hA0 hAn hMa hMc hM1 hD hInv h2 hsq zeroL oneL iL addL
      negL mulL sumL zeroPS onePS tPS addPS mulPS isPoly inA inM inAhat inMhat zeroP oneP addP mulP
      inAsh inMsh inM1 inM2
    let _ : Field K := @Field.ofMinimalAxioms K ⟨add⟩ ⟨mul⟩ ⟨neg⟩
      ⟨fun x => if x = zero then zero else inv x⟩ ⟨zero⟩ ⟨one⟩ hAa hA0 hAn hMa hMc hM1
      (fun a ha => by
        show mul a (if a = zero then zero else inv a) = one
        rw [if_neg (show ¬ a = zero from ha), hMc]
        exact hInv a ha)
      (by
        show (if zero = zero then zero else inv zero) = zero
        exact if_pos rfl)
      hD ⟨zero, one, fun h => h2 (by rw [← h]; exact hA0 zero)⟩
    have eA : ∀ a b : K, add a b = a + b := fun _ _ => rfl
    have eM : ∀ a b : K, mul a b = a * b := fun _ _ => rfl
    have e0 : zero = (0 : K) := rfl
    have e1 : one = (1 : K) := rfl
    have hFact : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r hr => hsq r (by
      rw [eA, eM, e0, e1]
      linear_combination hr)⟩
    obtain ⟨E, hE⟩ : ∃ E : K × K → QuadraticAlgebra K (-1) 0, ∀ u, E u = ⟨u.1, u.2⟩ :=
      ⟨_, fun _ => rfl⟩
    have hEre : ∀ u, (E u).re = u.1 := fun u => by rw [hE]
    have hEim : ∀ u, (E u).im = u.2 := fun u => by rw [hE]
    have Einj : ∀ u v, E u = E v → u = v := fun u v h =>
      Prod.ext ((hEre u).symm.trans ((congrArg QuadraticAlgebra.re h).trans (hEre v)))
        ((hEim u).symm.trans ((congrArg QuadraticAlgebra.im h).trans (hEim v)))
    obtain ⟨Ei, hEi⟩ : ∃ Ei : QuadraticAlgebra K (-1) 0 → K × K, ∀ z, E (Ei z) = z :=
      ⟨fun z => (z.re, z.im), fun z => QuadraticAlgebra.ext (hEre _) (hEim _)⟩
    have EA : ∀ u v, E (addL u v) = E u + E v := fun u v =>
      QuadraticAlgebra.ext ((hEre (addL u v)).trans (congrArg₂ add (hEre u).symm (hEre v).symm))
        ((hEim (addL u v)).trans (congrArg₂ add (hEim u).symm (hEim v).symm))
    have EN : ∀ u, E (negL u) = -E u := fun u =>
      QuadraticAlgebra.ext ((hEre (negL u)).trans (congrArg neg (hEre u).symm))
        ((hEim (negL u)).trans (congrArg neg (hEim u).symm))
    have EM : ∀ u v, E (mulL u v) = E u * E v := by
      intro u v
      apply QuadraticAlgebra.ext
      · refine (hEre (mulL u v)).trans ?_
        rw [QuadraticAlgebra.re_mul, hEre, hEre, hEim, hEim]
        show u.1 * v.1 + -(u.2 * v.2) = u.1 * v.1 + -1 * u.2 * v.2
        ring
      · refine (hEim (mulL u v)).trans ?_
        rw [QuadraticAlgebra.im_mul, hEre, hEre, hEim, hEim]
        show u.1 * v.2 + u.2 * v.1 = u.1 * v.2 + u.2 * v.1 + 0 * u.2 * v.2
        ring
    have E0 : E zeroL = 0 := QuadraticAlgebra.ext ((hEre zeroL).trans rfl) ((hEim zeroL).trans rfl)
    have E1 : E oneL = 1 := QuadraticAlgebra.ext ((hEre oneL).trans rfl) ((hEim oneL).trans rfl)
    have Ez : ∀ u, E u = 0 ↔ u = zeroL := fun u =>
      ⟨fun h => Einj _ _ (h.trans E0.symm), fun h => by rw [h]; exact E0⟩
    have ES : ∀ (F : ℕ → K × K) n, E (sumL n F) = ∑ k ∈ Finset.range n, E (F k) := by
      intro F n
      induction n with
      | zero =>
        show E zeroL = _
        rw [Finset.sum_range_zero]
        exact E0
      | succ n ih =>
        show E (addL (sumL n F) (F n)) = _
        rw [EA, ih, Finset.sum_range_succ]
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℕ → K × K) → PowerSeries (QuadraticAlgebra K (-1) 0),
        ∀ f n, PowerSeries.coeff n (Φ f) = E (f n) :=
      ⟨fun f => PowerSeries.mk fun n => E (f n), fun f n => PowerSeries.coeff_mk _ _⟩
    have ΦA : ∀ f g, Φ (addPS f g) = Φ f + Φ g := fun f g => PowerSeries.ext fun n => by
      rw [map_add, hΦ, hΦ, hΦ]
      exact EA (f n) (g n)
    have ΦM : ∀ f g, Φ (mulPS f g) = Φ f * Φ g := fun f g => PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hΦ]
      refine (ES (fun k => mulL (f k) (g (n - k))) (n + 1)).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      show E (mulL (f k) (g (n - k))) =
        PowerSeries.coeff k (Φ f) * PowerSeries.coeff (n - k) (Φ g)
      rw [EM, hΦ, hΦ]
    have Φ0 : Φ zeroPS = 0 := PowerSeries.ext fun n => by
      rw [hΦ, map_zero]
      exact E0
    have Φ1 : Φ onePS = 1 := PowerSeries.ext fun n => by
      rw [hΦ, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · rw [if_pos hn]
        exact (congrArg E (if_pos hn)).trans E1
      · rw [if_neg hn]
        exact (congrArg E (if_neg hn)).trans E0
    have ΦX : Φ tPS = PowerSeries.X := PowerSeries.ext fun n => by
      rw [hΦ, PowerSeries.coeff_X]
      by_cases hn : n = 1
      · rw [if_pos hn]
        exact (congrArg E (if_pos hn)).trans E1
      · rw [if_neg hn]
        exact (congrArg E (if_neg hn)).trans E0
    have Φinj : ∀ f g, Φ f = Φ g → f = g := fun f g h => funext fun n =>
      Einj _ _ ((hΦ f n).symm.trans (by rw [h, hΦ]))
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : PowerSeries (QuadraticAlgebra K (-1) 0) → ℕ → K × K,
        ∀ G, Φ (Ψ G) = G :=
      ⟨fun G n => Ei (PowerSeries.coeff n G), fun G => PowerSeries.ext fun n => by
        rw [hΦ]
        exact hEi _⟩
    have hc0 : ∀ f, PowerSeries.constantCoeff (Φ f) = E (f 0) := fun f => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ]
    have hZ0 : ∀ f, f 0 = zeroL ↔ PowerSeries.constantCoeff (Φ f) = 0 := fun f => by
      rw [hc0, Ez]
    have hIm : ∀ f, (f 0).2 = zero ↔ (PowerSeries.constantCoeff (Φ f)).im = 0 := fun f => by
      rw [hc0, hEim, e0]
    have hEq0 : ∀ f g, f 0 = g 0 ↔
        PowerSeries.constantCoeff (Φ f) = PowerSeries.constantCoeff (Φ g) := fun f g => by
      rw [hc0, hc0]
      exact ⟨congrArg E, Einj _ _⟩
    have hOne0 : ¬ onePS 0 = zeroL := fun h => by
      have h' := (hZ0 onePS).mp h
      rw [Φ1, map_one] at h'
      exact one_ne_zero h'
    obtain ⟨Pol, hPolD⟩ : ∃ Pol : PowerSeries (QuadraticAlgebra K (-1) 0) → Prop,
        ∀ G, Pol G ↔ ∃ N, ∀ n, N ≤ n → PowerSeries.coeff n G = 0 := ⟨_, fun _ => Iff.rfl⟩
    have hPol : ∀ f, isPoly f ↔ Pol (Φ f) := fun f => by
      rw [hPolD]
      show (∃ N, ∀ n, N ≤ n → f n = zeroL) ↔ _
      simp only [hΦ, Ez]
    have PA : ∀ F G, Pol F → Pol G → Pol (F + G) := by
      intro F G hF hG
      rw [hPolD] at hF hG ⊢
      obtain ⟨N, hN⟩ := hF
      obtain ⟨M, hM⟩ := hG
      exact ⟨max N M, fun n hn => by
        rw [map_add, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), add_zero]⟩
    have PN : ∀ F, Pol F → Pol (-F) := by
      intro F hF
      rw [hPolD] at hF ⊢
      obtain ⟨N, hN⟩ := hF
      exact ⟨N, fun n hn => by rw [map_neg, hN n hn, neg_zero]⟩
    have PS : ∀ F G, Pol F → Pol G → Pol (F - G) := by
      intro F G hF hG
      rw [sub_eq_add_neg]
      exact PA _ _ hF (PN _ hG)
    have PM : ∀ F G, Pol F → Pol G → Pol (F * G) := by
      intro F G hF hG
      rw [hPolD] at hF hG ⊢
      obtain ⟨N, hN⟩ := hF
      obtain ⟨M, hM⟩ := hG
      refine ⟨N + M, fun n hn => ?_⟩
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h : N ≤ p.1
      · rw [hN _ h, zero_mul]
      · rw [hM _ (by omega), mul_zero]
    have PC : ∀ c, Pol (PowerSeries.C c) := by
      intro c
      rw [hPolD]
      exact ⟨1, fun n hn => by rw [PowerSeries.coeff_C, if_neg (by omega)]⟩
    have P1 : Pol 1 := by
      rw [hPolD]
      exact ⟨1, fun n hn => by rw [PowerSeries.coeff_one, if_neg (by omega)]⟩
    have PX : Pol PowerSeries.X := by
      rw [hPolD]
      exact ⟨2, fun n hn => by rw [PowerSeries.coeff_X, if_neg (by omega)]⟩
    have hInA : ∀ f, inA f ↔ Pol (Φ f) ∧ (PowerSeries.constantCoeff (Φ f)).im = 0 := fun f =>
      and_congr (hPol f) (hIm f)
    have hInM : ∀ f, inM f ↔ Pol (Φ f) ∧ PowerSeries.constantCoeff (Φ f) = 0 := fun f =>
      and_congr (hPol f) (hZ0 f)
    have hRinv : ∀ c : QuadraticAlgebra K (-1) 0, c.im = 0 → c ≠ 0 → (c⁻¹).im = 0 := by
      intro c hc hc0
      have hre : c.re ≠ 0 := fun h => hc0 (QuadraticAlgebra.ext h hc)
      have hd : c * ⟨c.re⁻¹, 0⟩ = 1 := by
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, hc]
          show c.re * c.re⁻¹ + -1 * 0 * 0 = 1
          rw [mul_inv_cancel₀ hre]
          ring
        · rw [QuadraticAlgebra.im_mul, hc]
          show c.re * 0 + 0 * c.re⁻¹ + 0 * 0 * 0 = 0
          ring
      exact (congrArg QuadraticAlgebra.im (inv_eq_of_mul_eq_one_right hd)).trans rfl
    have hCC : ∀ c : QuadraticAlgebra K (-1) 0, c ≠ 0 →
        PowerSeries.C c⁻¹ * PowerSeries.C c = 1 := fun c hc => by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have hOneA : inA onePS := (hInA _).mpr ⟨by rw [Φ1]; exact P1,
      by rw [Φ1, map_one, QuadraticAlgebra.im_one]⟩
    have hOneAh : inAhat onePS := (hIm _).mpr (by rw [Φ1, map_one, QuadraticAlgebra.im_one])
    have INT : ∀ F : PowerSeries (QuadraticAlgebra K (-1) 0), ∃ A1 A0,
        (PowerSeries.constantCoeff A1).im = 0 ∧ (PowerSeries.constantCoeff A0).im = 0 ∧
        F * F + (A1 * F + A0) = 0 ∧ (Pol F → Pol A1 ∧ Pol A0) := by
      intro F
      obtain ⟨c, hc⟩ : ∃ c, PowerSeries.constantCoeff F = c := ⟨_, rfl⟩
      obtain ⟨cb, hcb1, hcb2⟩ : ∃ cb : QuadraticAlgebra K (-1) 0, cb.re = c.re ∧ cb.im = -c.im :=
        ⟨⟨c.re, -c.im⟩, rfl, rfl⟩
      refine ⟨-(PowerSeries.C c + PowerSeries.C cb) - (F - PowerSeries.C c) - (F - PowerSeries.C c),
        PowerSeries.C c * PowerSeries.C cb + (PowerSeries.C c + PowerSeries.C cb) *
          (F - PowerSeries.C c) + (F - PowerSeries.C c) * (F - PowerSeries.C c),
        ?_, ?_, by ring, fun hF => ⟨?_, ?_⟩⟩
      · simp only [map_sub, map_neg, map_add, PowerSeries.constantCoeff_C, hc, sub_self, sub_zero,
          QuadraticAlgebra.im_neg, QuadraticAlgebra.im_add, hcb2]
        ring
      · simp only [map_add, map_mul, map_sub, PowerSeries.constantCoeff_C, hc, sub_self, mul_zero,
          add_zero, QuadraticAlgebra.im_mul, hcb1, hcb2]
        ring
      · exact PS _ _ (PS _ _ (PN _ (PA _ _ (PC c) (PC cb))) (PS _ _ hF (PC c))) (PS _ _ hF (PC c))
      · exact PA _ _ (PA _ _ (PM _ _ (PC c) (PC cb))
          (PM _ _ (PA _ _ (PC c) (PC cb)) (PS _ _ hF (PC c))))
          (PM _ _ (PS _ _ hF (PC c)) (PS _ _ hF (PC c)))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    -- Part 1
    · intro f g _ _ h
      have h' := congrArg Φ h
      rw [ΦM, Φ0] at h'
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact Or.inl (Φinj _ _ (h0.trans Φ0.symm))
      · exact Or.inr (Φinj _ _ (h0.trans Φ0.symm))
    · intro f hf
      obtain ⟨A1, A0, h1, h0, he, hp⟩ := INT (Φ f)
      have hp' := hp ((hPol f).mp hf)
      refine ⟨Ψ A1, Ψ A0, (hInA _).mpr ⟨?_, ?_⟩, (hInA _).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hΨ]
        exact hp'.1
      · rw [hΨ]
        exact h1
      · rw [hΨ]
        exact hp'.2
      · rw [hΨ]
        exact h0
      · apply Φinj
        rw [ΦA, ΦM, ΦA, ΦM, hΨ, hΨ, Φ0]
        exact he
    · refine ⟨(hInA tPS).mpr ⟨?_, ?_⟩, fun h => ?_, fun f hf => (hInA _).mpr ⟨?_, ?_⟩⟩
      · rw [ΦX]
        exact PX
      · rw [ΦX, PowerSeries.constantCoeff_X, QuadraticAlgebra.im_zero]
      · have h' := congrArg Φ h
        rw [ΦX, Φ0] at h'
        exact PowerSeries.X_ne_zero h'
      · rw [ΦM, ΦX]
        exact PM _ _ PX ((hPol f).mp hf)
      · rw [ΦM, ΦX, map_mul, PowerSeries.constantCoeff_X, zero_mul, QuadraticAlgebra.im_zero]
    · intro f hfA hfM
      rw [hInA] at hfA
      rw [hInM] at hfM
      obtain ⟨hP, hI0⟩ := hfA
      have hc : PowerSeries.constantCoeff (Φ f) ≠ 0 := fun h => hfM ⟨hP, h⟩
      refine ⟨Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹),
        Ψ (1 - Φ f * PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹), ?_, ?_, ?_⟩
      · rw [hInA, hΨ]
        refine ⟨PC _, ?_⟩
        rw [PowerSeries.constantCoeff_C]
        exact hRinv _ hI0 hc
      · rw [hInM, hΨ]
        refine ⟨PS _ _ P1 (PM _ _ hP (PC _)), ?_⟩
        rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, mul_inv_cancel₀ hc, sub_self]
      · apply Φinj
        rw [ΦA, ΦM, hΨ, hΨ, Φ1]
        ring
    · intro P hPadd hPmul hPA f hf
      have hFp := (hPol f).mp hf
      constructor
      · intro hPf
        rw [hInM]
        refine ⟨hFp, ?_⟩
        by_contra hc
        have hT : P (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f)) - Φ f)) := by
          refine (hPA _ ((hInA _).mpr ⟨?_, ?_⟩)).mpr ((hInM _).mpr ⟨?_, ?_⟩)
          · rw [hΨ]
            exact PS _ _ (PC _) hFp
          · rw [hΨ, map_sub, PowerSeries.constantCoeff_C, sub_self, QuadraticAlgebra.im_zero]
          · rw [hΨ]
            exact PS _ _ (PC _) hFp
          · rw [hΨ, map_sub, PowerSeries.constantCoeff_C, sub_self]
        have hg0 := hPadd _ _ hf ((hPol _).mpr (by rw [hΨ]; exact PS _ _ (PC _) hFp)) hPf hT
        have hg1 := hPmul (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹)) _
          ((hPol _).mpr (by rw [hΨ]; exact PC _))
          ((hPol _).mpr (by rw [ΦA, hΨ]; exact PA _ _ hFp (PS _ _ (PC _) hFp))) hg0
        have he : mulPS (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹))
            (addPS f (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f)) - Φ f))) = onePS := by
          apply Φinj
          rw [ΦM, ΦA, hΨ, hΨ, Φ1]
          linear_combination hCC _ hc
        rw [he] at hg1
        have h' := ((hInM _).mp ((hPA _ hOneA).mp hg1)).2
        rw [Φ1, map_one] at h'
        exact one_ne_zero h'
      · intro hM
        have hA : inA f := (hInA f).mpr ⟨hFp, by
          rw [((hInM f).mp hM).2, QuadraticAlgebra.im_zero]⟩
        exact (hPA f hA).mpr hM
    -- Part 2
    · intro f hfA hfM
      have hI := (hIm f).mp hfA
      have hc : PowerSeries.constantCoeff (Φ f) ≠ 0 := fun h => hfM ((hZ0 f).mpr h)
      refine ⟨Ψ (Φ f)⁻¹, (hIm _).mpr ?_, ?_⟩
      · rw [hΨ, PowerSeries.constantCoeff_inv]
        exact hRinv _ hI hc
      · apply Φinj
        rw [ΦM, hΨ, Φ1]
        exact PowerSeries.mul_inv_cancel _ hc
    · intro f
      obtain ⟨A1, A0, h1, h0, he, _⟩ := INT (Φ f)
      refine ⟨Ψ A1, Ψ A0, (hIm _).mpr ?_, (hIm _).mpr ?_, ?_⟩
      · rw [hΨ]
        exact h1
      · rw [hΨ]
        exact h0
      · apply Φinj
        rw [ΦA, ΦM, ΦA, ΦM, hΨ, hΨ, Φ0]
        exact he
    · refine ⟨(hIm _).mpr ?_, fun f h => ?_, fun f => (hIm _).mpr ?_⟩
      · rw [ΦX, PowerSeries.constantCoeff_X, QuadraticAlgebra.im_zero]
      · have h' := congrArg Φ h
        rw [ΦM, ΦX, Φ0] at h'
        exact Φinj _ _ (((mul_eq_zero.mp h').resolve_left PowerSeries.X_ne_zero).trans Φ0.symm)
      · rw [ΦM, ΦX, map_mul, PowerSeries.constantCoeff_X, zero_mul, QuadraticAlgebra.im_zero]
    · intro P hPadd hPmul hPA f
      constructor
      · intro hPf
        by_contra hfM
        have hc : PowerSeries.constantCoeff (Φ f) ≠ 0 := fun h => hfM ((hZ0 f).mpr h)
        have hT : P (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f)) - Φ f)) := by
          refine (hPA _ ((hIm _).mpr ?_)).mpr ((hZ0 _).mpr ?_)
          · rw [hΨ, map_sub, PowerSeries.constantCoeff_C, sub_self, QuadraticAlgebra.im_zero]
          · rw [hΨ, map_sub, PowerSeries.constantCoeff_C, sub_self]
        have hg1 := hPmul (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹)) _
          (hPadd _ _ hPf hT)
        have he : mulPS (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f))⁻¹))
            (addPS f (Ψ (PowerSeries.C (PowerSeries.constantCoeff (Φ f)) - Φ f))) = onePS := by
          apply Φinj
          rw [ΦM, ΦA, hΨ, hΨ, Φ1]
          linear_combination hCC _ hc
        rw [he] at hg1
        have h' := (hZ0 _).mp ((hPA _ hOneAh).mp hg1)
        rw [Φ1, map_one] at h'
        exact one_ne_zero h'
      · intro hM
        exact (hPA f ((hIm f).mpr (by rw [(hZ0 f).mp hM, QuadraticAlgebra.im_zero]))).mpr hM
    -- Part 3 (a)
    · obtain ⟨I, hI⟩ : ∃ I, E iL = I := ⟨_, rfl⟩
      have hII : I * I = -1 := by
        rw [← hI]
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, hEre, hEim]
          show (0 : K) * 0 + -1 * 1 * 1 = -1
          ring
        · rw [QuadraticAlgebra.im_mul, hEre, hEim]
          show (0 : K) * 1 + 1 * 0 + 0 * 1 * 1 = -0
          ring
      have h2Q : (2 : QuadraticAlgebra K (-1) 0) ≠ 0 := by
        intro h
        have h' := congrArg QuadraticAlgebra.re h
        rw [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] at h'
        exact h2 (by rw [eA, e1, e0]; linear_combination h')
      have h22 : (2 : QuadraticAlgebra K (-1) 0) * 2⁻¹ = 1 := mul_inv_cancel₀ h2Q
      refine ⟨fun w => (Ei ((E w.1 + E w.2) * 2⁻¹), Ei ((E w.1 - E w.2) * (-I) * 2⁻¹)), ?_⟩
      intro split
      have hS1 : ∀ z, E (split z).1 = E z.1 + E z.2 * I := fun z => by
        show E (addL z.1 (mulL z.2 iL)) = _
        rw [EA, EM, hI]
      have hS2 : ∀ z, E (split z).2 = E z.1 - E z.2 * I := fun z => by
        show E (addL z.1 (negL (mulL z.2 iL))) = _
        rw [EA, EN, EM, hI, sub_eq_add_neg]
      refine ⟨fun z => Prod.ext (Einj _ _ ?_) (Einj _ _ ?_),
        fun w => Prod.ext (Einj _ _ ?_) (Einj _ _ ?_), fun z1 z2 => ?_⟩
      · show E (Ei ((E (split z).1 + E (split z).2) * 2⁻¹)) = E z.1
        rw [hEi, hS1, hS2]
        linear_combination E z.1 * h22
      · show E (Ei ((E (split z).1 - E (split z).2) * (-I) * 2⁻¹)) = E z.2
        rw [hEi, hS1, hS2]
        linear_combination (-2 * E z.2 * 2⁻¹) * hII + E z.2 * h22
      · rw [hS1]
        show E (Ei ((E w.1 + E w.2) * 2⁻¹)) + E (Ei ((E w.1 - E w.2) * (-I) * 2⁻¹)) * I = E w.1
        rw [hEi, hEi]
        linear_combination E w.1 * h22 - (E w.1 - E w.2) * 2⁻¹ * hII
      · rw [hS2]
        show E (Ei ((E w.1 + E w.2) * 2⁻¹)) - E (Ei ((E w.1 - E w.2) * (-I) * 2⁻¹)) * I = E w.2
        rw [hEi, hEi]
        linear_combination E w.2 * h22 + (E w.1 - E w.2) * 2⁻¹ * hII
      · intro mulLT
        have hT1 : E (mulLT z1 z2).1 = E z1.1 * E z2.1 - E z1.2 * E z2.2 := by
          show E (addL (mulL z1.1 z2.1) (negL (mulL z1.2 z2.2))) = _
          rw [EA, EN, EM, EM, sub_eq_add_neg]
        have hT2 : E (mulLT z1 z2).2 = E z1.1 * E z2.2 + E z1.2 * E z2.1 := by
          show E (addL (mulL z1.1 z2.2) (mulL z1.2 z2.1)) = _
          rw [EA, EM, EM]
        refine Prod.ext (Einj _ _ ?_) (Einj _ _ ?_)
        · show E (split (mulLT z1 z2)).1 = E (mulL (split z1).1 (split z2).1)
          rw [hS1, EM, hS1, hS1, hT1, hT2]
          linear_combination (-(E z1.2 * E z2.2)) * hII
        · show E (split (mulLT z1 z2)).2 = E (mulL (split z1).2 (split z2).2)
          rw [hS2, EM, hS2, hS2, hT1, hT2]
          linear_combination (-(E z1.2 * E z2.2)) * hII
    -- Part 3 (b)
    · intro p hp hpM
      have hp' := (hEq0 p.1 p.2).mp hp
      have hpM' : ¬ (p.1 0 = zeroL ∧ p.2 0 = zeroL) := hpM
      have hc1 : PowerSeries.constantCoeff (Φ p.1) ≠ 0 := fun h =>
        hpM' ⟨(hZ0 _).mpr h, (hZ0 _).mpr (hp'.symm.trans h)⟩
      have hc2 : PowerSeries.constantCoeff (Φ p.2) ≠ 0 := fun h => hc1 (hp'.trans h)
      refine ⟨(Ψ (Φ p.1)⁻¹, Ψ (Φ p.2)⁻¹), (hEq0 (Ψ (Φ p.1)⁻¹) (Ψ (Φ p.2)⁻¹)).mpr ?_,
        Prod.ext ?_ ?_⟩
      · rw [hΨ, hΨ, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_inv, hp']
      · show mulPS p.1 (Ψ (Φ p.1)⁻¹) = onePS
        apply Φinj
        rw [ΦM, hΨ, Φ1]
        exact PowerSeries.mul_inv_cancel _ hc1
      · show mulPS p.2 (Ψ (Φ p.2)⁻¹) = onePS
        apply Φinj
        rw [ΦM, hΨ, Φ1]
        exact PowerSeries.mul_inv_cancel _ hc2
    · intro p
      refine ⟨(Ψ (-(Φ p.1 + Φ p.2)), Ψ (-(Φ p.1 + Φ p.2))),
        (Ψ (Φ p.1 * Φ p.2), Ψ (Φ p.1 * Φ p.2)), rfl, rfl, Prod.ext ?_ ?_⟩
      · show addPS (mulPS p.1 p.1)
          (addPS (mulPS (Ψ (-(Φ p.1 + Φ p.2))) p.1) (Ψ (Φ p.1 * Φ p.2))) = zeroPS
        apply Φinj
        rw [ΦA, ΦM, ΦA, ΦM, hΨ, hΨ, Φ0]
        ring
      · show addPS (mulPS p.2 p.2)
          (addPS (mulPS (Ψ (-(Φ p.1 + Φ p.2))) p.2) (Ψ (Φ p.1 * Φ p.2))) = zeroPS
        apply Φinj
        rw [ΦA, ΦM, ΦA, ΦM, hΨ, hΨ, Φ0]
        ring
    · refine ⟨rfl, fun p h => ?_,
        fun p => (hEq0 (mulPS tPS p.1) (mulPS tPS p.2)).mpr ?_⟩
      · have k1 : mulPS tPS p.1 = zeroPS := congrArg Prod.fst h
        have k2 : mulPS tPS p.2 = zeroPS := congrArg Prod.snd h
        have l1 := congrArg Φ k1
        have l2 := congrArg Φ k2
        rw [ΦM, ΦX, Φ0] at l1
        rw [ΦM, ΦX, Φ0] at l2
        exact Prod.ext
          (Φinj _ _ (((mul_eq_zero.mp l1).resolve_left PowerSeries.X_ne_zero).trans Φ0.symm))
          (Φinj _ _ (((mul_eq_zero.mp l2).resolve_left PowerSeries.X_ne_zero).trans Φ0.symm))
      · rw [ΦM, ΦM, ΦX, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_mul]
    -- Part 3 (c)
    · intro p hp
      have hp' : p.1 0 = p.2 0 := hp
      show p.1 0 = zeroL ↔ p.1 0 = zeroL ∧ p.2 0 = zeroL
      rw [← hp']
      exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
    · intro p hp
      have hc : PowerSeries.constantCoeff (Φ p.1) ≠ 0 := fun h => hp ((hZ0 _).mpr h)
      refine ⟨(Ψ (Φ p.1)⁻¹, zeroPS), (zeroPS, onePS), rfl, Prod.ext ?_ ?_⟩
      · show addPS (mulPS p.1 (Ψ (Φ p.1)⁻¹)) zeroPS = onePS
        apply Φinj
        rw [ΦA, ΦM, hΨ, Φ0, Φ1, add_zero]
        exact PowerSeries.mul_inv_cancel _ hc
      · show addPS (mulPS p.2 zeroPS) onePS = onePS
        apply Φinj
        rw [ΦA, ΦM, Φ0, mul_zero, zero_add]
    · intro p hp
      have hp' : p.1 0 = p.2 0 := hp
      show p.2 0 = zeroL ↔ p.1 0 = zeroL ∧ p.2 0 = zeroL
      rw [hp']
      exact ⟨fun h => ⟨h, h⟩, fun h => h.2⟩
    · intro p hp
      have hc : PowerSeries.constantCoeff (Φ p.2) ≠ 0 := fun h => hp ((hZ0 _).mpr h)
      refine ⟨(zeroPS, Ψ (Φ p.2)⁻¹), (onePS, zeroPS), rfl, Prod.ext ?_ ?_⟩
      · show addPS (mulPS p.1 zeroPS) onePS = onePS
        apply Φinj
        rw [ΦA, ΦM, Φ0, mul_zero, zero_add]
      · show addPS (mulPS p.2 (Ψ (Φ p.2)⁻¹)) zeroPS = onePS
        apply Φinj
        rw [ΦA, ΦM, hΨ, Φ0, Φ1, add_zero]
        exact PowerSeries.mul_inv_cancel _ hc
    · exact ⟨(zeroPS, onePS), rfl, hOne0⟩
    -- Part 3 (d)
    · intro P hPadd hPmul hPprime hPA
      have hP0 : P zeroP :=
        (hPA zeroP rfl).mpr (show zeroP.1 0 = zeroL ∧ zeroP.2 0 = zeroL from ⟨rfl, rfl⟩)
      have hP1 : ¬ P oneP := fun h => by
        have hm : oneP.1 0 = zeroL ∧ oneP.2 0 = zeroL := (hPA oneP rfl).mp h
        exact hOne0 hm.1
      have he12 : mulP (onePS, zeroPS) (zeroPS, onePS) = zeroP := Prod.ext
        (by
          show mulPS onePS zeroPS = zeroPS
          apply Φinj
          rw [ΦM, Φ0, mul_zero])
        (by
          show mulPS zeroPS onePS = zeroPS
          apply Φinj
          rw [ΦM, Φ0, zero_mul])
      have hsum : addP (onePS, zeroPS) (zeroPS, onePS) = oneP := Prod.ext
        (by
          show addPS onePS zeroPS = onePS
          apply Φinj
          rw [ΦA, Φ0, add_zero])
        (by
          show addPS zeroPS onePS = onePS
          apply Φinj
          rw [ΦA, Φ0, zero_add])
      rcases hPprime (onePS, zeroPS) (zeroPS, onePS) (by rw [he12]; exact hP0) with h1 | h2
      · right
        intro p
        constructor
        · intro hp
          by_contra hn
          have hc : PowerSeries.constantCoeff (Φ p.2) ≠ 0 := fun h => hn ((hZ0 _).mpr h)
          have hq := hPmul (zeroPS, Ψ (Φ p.2)⁻¹) p hp
          have hq' : mulP (zeroPS, Ψ (Φ p.2)⁻¹) p = (zeroPS, onePS) := Prod.ext
            (by
              show mulPS zeroPS p.1 = zeroPS
              apply Φinj
              rw [ΦM, Φ0, zero_mul])
            (by
              show mulPS (Ψ (Φ p.2)⁻¹) p.2 = onePS
              apply Φinj
              rw [ΦM, hΨ, Φ1]
              exact PowerSeries.inv_mul_cancel _ hc)
          rw [hq'] at hq
          have hs := hPadd _ _ h1 hq
          rw [hsum] at hs
          exact hP1 hs
        · intro hp
          have hp' : p.2 0 = zeroL := hp
          have hA : P (p.2, p.2) :=
            (hPA (p.2, p.2) rfl).mpr (show p.2 0 = zeroL ∧ p.2 0 = zeroL from ⟨hp', hp'⟩)
          have hB := hPmul (Ψ (Φ p.1 - Φ p.2), zeroPS) (onePS, zeroPS) h1
          have he : addP (p.2, p.2) (mulP (Ψ (Φ p.1 - Φ p.2), zeroPS) (onePS, zeroPS)) = p :=
            Prod.ext
              (by
                show addPS p.2 (mulPS (Ψ (Φ p.1 - Φ p.2)) onePS) = p.1
                apply Φinj
                rw [ΦA, ΦM, hΨ, Φ1]
                ring)
              (by
                show addPS p.2 (mulPS zeroPS zeroPS) = p.2
                apply Φinj
                rw [ΦA, ΦM, Φ0, mul_zero, add_zero])
          have hs := hPadd _ _ hA hB
          rw [he] at hs
          exact hs
      · left
        intro p
        constructor
        · intro hp
          by_contra hn
          have hc : PowerSeries.constantCoeff (Φ p.1) ≠ 0 := fun h => hn ((hZ0 _).mpr h)
          have hq := hPmul (Ψ (Φ p.1)⁻¹, zeroPS) p hp
          have hq' : mulP (Ψ (Φ p.1)⁻¹, zeroPS) p = (onePS, zeroPS) := Prod.ext
            (by
              show mulPS (Ψ (Φ p.1)⁻¹) p.1 = onePS
              apply Φinj
              rw [ΦM, hΨ, Φ1]
              exact PowerSeries.inv_mul_cancel _ hc)
            (by
              show mulPS zeroPS p.2 = zeroPS
              apply Φinj
              rw [ΦM, Φ0, zero_mul])
          rw [hq'] at hq
          have hs := hPadd _ _ hq h2
          rw [hsum] at hs
          exact hP1 hs
        · intro hp
          have hp' : p.1 0 = zeroL := hp
          have hA : P (p.1, p.1) :=
            (hPA (p.1, p.1) rfl).mpr (show p.1 0 = zeroL ∧ p.1 0 = zeroL from ⟨hp', hp'⟩)
          have hB := hPmul (zeroPS, Ψ (Φ p.2 - Φ p.1)) (zeroPS, onePS) h2
          have he : addP (p.1, p.1) (mulP (zeroPS, Ψ (Φ p.2 - Φ p.1)) (zeroPS, onePS)) = p :=
            Prod.ext
              (by
                show addPS p.1 (mulPS zeroPS zeroPS) = p.1
                apply Φinj
                rw [ΦA, ΦM, Φ0, mul_zero, add_zero])
              (by
                show addPS p.1 (mulPS (Ψ (Φ p.2 - Φ p.1)) onePS) = p.2
                apply Φinj
                rw [ΦA, ΦM, hΨ, Φ1]
                ring)
          have hs := hPadd _ _ hA hB
          rw [he] at hs
          exact hs
    -- Part 3 (e)
    · rintro ⟨φ, hφ⟩
      obtain ⟨P1, a1, b1, c1⟩ := hφ inM1 (Or.inl fun _ => Iff.rfl)
      obtain ⟨P2, a2, b2, c2⟩ := hφ inM2 (Or.inr fun _ => Iff.rfl)
      have hPP : P1 = P2 := funext fun f => propext
        ⟨fun h => (a2 f (b1 f h)).mpr ((a1 f (b1 f h)).mp h),
          fun h => (a1 f (b2 f h)).mpr ((a2 f (b2 f h)).mp h)⟩
      subst hPP
      exact hOne0 ((c2 (zeroPS, onePS)).mp ((c1 (zeroPS, onePS)).mpr rfl))
  -- Part 4
  · exact ⟨ZMod 3, 0, 1, (· + ·), (· * ·), (- ·), (·⁻¹), add_assoc, add_comm, zero_add,
      neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add, fun _ hx => inv_mul_cancel₀ hx,
      by decide, by decide⟩
