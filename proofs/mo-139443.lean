import OMAStatements.S_mo_139443
import Mathlib

/-!
Write `τ_h` for the translation operator `v ↦ v (· + h)` and `D h j = (τ_h - 1)^j`, obtained as
`aeval τ_h ((X - 1)^j)`; the forward difference `fdiff j h` is `D h j`.  From
`(X^2 - 1)^r = (X + 1)^r (X - 1)^r` we get `D (2h) r = Σ C(r,i) τ_{ih} D h r`, hence
`‖D (2h) r u‖_p ≤ 2^r ‖D h r u‖_p` and `ω(2t) ≤ 2^r ω(t)` for the modulus `ω`.
Iterating, `ω(s) ≤ (2s/t)^r ω(t)` for `0 < t ≤ s`, so if `ω(s) ≠ 0` the integrand is
`≥ c / t` near `0` and the integral diverges.  Hence `ω ≡ 0`, so `D h r u = 0` a.e. for every `h`.
A function of `L^p(ℝ^d)` which is a.e. invariant under a translation `h ≠ 0` vanishes a.e.
(its integral on a ball equals its integral on any number of disjoint translated balls), and
`D h (j+1) u = τ_h (D h j u) - D h j u`; descending induction gives `u = D h 0 u = 0` a.e.
-/

open MeasureTheory ENNReal in
open OMA.S_mo_139443 in
theorem OMA.solution : type_of% @OMA.S_mo_139443.main := by
  intro d hd r _ p q hp hq u hu hint
  obtain ⟨P, hP⟩ : ∃ P : ℝ≥0∞, P = ENNReal.ofReal p := ⟨_, rfl⟩
  rw [← hP] at hu hint
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hPtop : P ≠ ⊤ := by
    rw [hP]
    exact ENNReal.ofReal_ne_top
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact ENNReal.one_le_ofReal.2 hp
  have hPpos : 0 < P.toReal := by
    rw [hP, ENNReal.toReal_ofReal (by linarith)]
    linarith
  -- translation operators
  obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin d) → Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ h v x, τ h v x = v (x + h) :=
    ⟨fun h => LinearMap.funLeft ℝ ℝ (fun x => x + h), fun _ _ _ => rfl⟩
  have T1 : ∀ (h : EuclideanSpace ℝ (Fin d)) (k : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : EuclideanSpace ℝ (Fin d)), ((τ h) ^ k) v x = v (x + (k : ℝ) • h) := by
    intro h k
    induction k with
    | zero =>
      intro v x
      simp
    | succ k ih =>
      intro v x
      rw [pow_succ, Module.End.mul_apply, ih, hτ]
      congr 1
      push_cast
      rw [add_smul, one_smul, add_assoc]
  have hdeg : ∀ (a : ℝ) (j : ℕ), ((Polynomial.X + Polynomial.C a) ^ j).natDegree < j + 1 :=
    fun a j => Polynomial.natDegree_pow_le.trans_lt (by rw [Polynomial.natDegree_X_add_C]; omega)
  have hexp : ∀ (h : EuclideanSpace ℝ (Fin d)) (a : ℝ) (j : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : EuclideanSpace ℝ (Fin d)),
      (Polynomial.aeval (τ h) ((Polynomial.X + Polynomial.C a) ^ j)) v x
        = ∑ i ∈ Finset.range (j + 1), (a ^ (j - i) * (j.choose i : ℝ)) * v (x + (i : ℝ) • h) := by
    intro h a j v x
    rw [Polynomial.aeval_eq_sum_range' (hdeg a j), LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [LinearMap.smul_apply, Pi.smul_apply, T1, Polynomial.coeff_X_add_C_pow, smul_eq_mul]
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin d) → ℕ →
      Module.End ℝ (EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ h j, D h j = Polynomial.aeval (τ h) ((Polynomial.X + Polynomial.C (-1 : ℝ)) ^ j) :=
    ⟨_, fun _ _ => rfl⟩
  have Dfd : ∀ (h : EuclideanSpace ℝ (Fin d)) (j : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ),
      fdiff j h v = D h j v := by
    intro h j v
    rw [hD]
    funext x
    rw [hexp]
    unfold fdiff
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : j + i = (j - i) + 2 * i := by omega
    rw [e, pow_add, pow_mul]
    norm_num
  have Pas : ∀ (h : EuclideanSpace ℝ (Fin d)) (j : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : EuclideanSpace ℝ (Fin d)), D h (j + 1) v x = D h j v (x + h) - D h j v x := by
    intro h j v x
    rw [hD, hD, pow_succ', map_mul, Module.End.mul_apply, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, LinearMap.add_apply, Pi.add_apply, hτ, Module.algebraMap_end_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have D0 : ∀ (h : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d) → ℝ), D h 0 v = v := by
    intro h v
    rw [hD, pow_zero, map_one, Module.End.one_apply]
  have Sc : ∀ (h : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : EuclideanSpace ℝ (Fin d)), D ((2 : ℝ) • h) r v x
        = ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * D h r v (x + (i : ℝ) • h) := by
    intro h v x
    have hτ2 : τ ((2 : ℝ) • h) = Polynomial.aeval (τ h) (Polynomial.X ^ 2 : Polynomial ℝ) := by
      rw [Polynomial.aeval_X_pow]
      apply LinearMap.ext
      intro w
      funext y
      simp only [hτ, T1, Nat.cast_ofNat]
    have hpoly : ((Polynomial.X + Polynomial.C (-1 : ℝ)) ^ r).comp (Polynomial.X ^ 2)
        = (Polynomial.X + Polynomial.C 1) ^ r * (Polynomial.X + Polynomial.C (-1 : ℝ)) ^ r := by
      rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        ← mul_pow]
      congr 1
      simp only [map_neg, map_one]
      ring
    rw [hD, hD, hτ2, ← Polynomial.aeval_comp, hpoly, map_mul, Module.End.mul_apply, hexp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [one_pow, one_mul]
  have hMem : ∀ (h : EuclideanSpace ℝ (Fin d)) (j : ℕ), MemLp (D h j u) P volume := by
    intro h j
    induction j with
    | zero =>
      rw [D0 h u]
      exact hu
    | succ j ih =>
      have e : D h (j + 1) u = (D h j u) ∘ (fun x => x + h) - D h j u := by
        funext x
        exact Pas h j u x
      rw [e]
      exact (ih.comp_measurePreserving (measurePreserving_add_right volume h)).sub ih
  have hScN : ∀ h : EuclideanSpace ℝ (Fin d),
      eLpNorm (D ((2 : ℝ) • h) r u) P volume ≤ 2 ^ r * eLpNorm (D h r u) P volume := by
    intro h
    have hm : AEStronglyMeasurable (D h r u) volume := (hMem h r).1
    have e : D ((2 : ℝ) • h) r u = ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) • ((D h r u) ∘ (fun x => x + (i : ℝ) • h)) := by
      funext x
      rw [Finset.sum_apply]
      exact Sc h u x
    rw [e]
    refine (eLpNorm_sum_le (fun i _ => (hm.comp_measurePreserving
      (measurePreserving_add_right volume _)).const_smul _) hP1).trans (le_of_eq ?_)
    have hterm : ∀ i ∈ Finset.range (r + 1),
        eLpNorm ((r.choose i : ℝ) • ((D h r u) ∘ (fun x => x + (i : ℝ) • h))) P volume
          = (r.choose i : ℝ≥0∞) * eLpNorm (D h r u) P volume := by
      intro i _
      rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving hm
        (measurePreserving_add_right volume _), Real.enorm_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat]
  -- the modulus of smoothness
  have hωle : ∀ (h : EuclideanSpace ℝ (Fin d)) (t : ℝ), ‖h‖ ≤ t →
      eLpNorm (fdiff r h u) P volume ≤ modSm r u P t := by
    intro h t ht
    unfold modSm
    exact le_iSup₂ (f := fun h (_ : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t) =>
      eLpNorm (fdiff r h u) P volume) h (by rw [mem_closedBall_zero_iff]; exact ht)
  have hωmono : ∀ t t' : ℝ, t ≤ t' → modSm r u P t ≤ modSm r u P t' := by
    intro t t' htt
    unfold modSm
    exact biSup_mono (fun h hh => Metric.closedBall_subset_closedBall htt hh)
  have hωsc : ∀ t : ℝ, 0 ≤ t → modSm r u P (2 * t) ≤ 2 ^ r * modSm r u P t := by
    intro t _
    conv_lhs => unfold modSm
    refine iSup₂_le (fun h hh => ?_)
    rw [mem_closedBall_zero_iff] at hh
    have e : h = (2 : ℝ) • ((1 / 2 : ℝ) • h) := by
      rw [smul_smul]
      norm_num
    rw [e, Dfd]
    refine (hScN _).trans ?_
    rw [← Dfd]
    refine mul_le_mul_right (hωle _ t ?_) _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  -- the modulus vanishes
  have hω0 : ∀ s : ℝ, 0 < s → modSm r u P s = 0 := by
    intro s hs
    by_contra hne
    have G : ∀ k : ℕ, ∀ t : ℝ, 0 < t → s ≤ 2 ^ k * t →
        modSm r u P s ≤ ((2 : ℝ≥0∞) ^ r) ^ k * modSm r u P t := by
      intro k
      induction k with
      | zero =>
        intro t _ hst
        rw [pow_zero, one_mul] at hst
        rw [pow_zero, one_mul]
        exact hωmono _ _ hst
      | succ k ih =>
        intro t ht hst
        have h1 := ih (2 * t) (by positivity) (by rw [pow_succ] at hst; linarith)
        calc modSm r u P s ≤ ((2 : ℝ≥0∞) ^ r) ^ k * modSm r u P (2 * t) := h1
          _ ≤ ((2 : ℝ≥0∞) ^ r) ^ k * (2 ^ r * modSm r u P t) :=
            mul_le_mul_right (hωsc t ht.le) _
          _ = ((2 : ℝ≥0∞) ^ r) ^ (k + 1) * modSm r u P t := by ring
    have hc : ∀ t ∈ Set.Ioc (0 : ℝ) s, ENNReal.ofReal (((2 * s) ^ r)⁻¹) * modSm r u P s
        ≤ ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u P t := by
      intro t ht
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near
        (show (1 : ℝ) ≤ s / t from (one_le_div ht.1).2 ht.2) one_lt_two
      have hst : s ≤ 2 ^ (n + 1) * t := by
        have := (div_lt_iff₀ ht.1).1 hn2
        linarith
      have hk : (2 : ℝ) ^ (n + 1) * t ≤ 2 * s := by
        have := (le_div_iff₀ ht.1).1 hn1
        rw [pow_succ]
        nlinarith
      have hG := G (n + 1) t ht.1 hst
      have hpow : ((2 : ℝ≥0∞) ^ r) ^ (n + 1) ≤ ENNReal.ofReal ((2 * s / t) ^ r) := by
        rw [← pow_mul, mul_comm r (n + 1), pow_mul,
          ENNReal.ofReal_pow (div_nonneg (by linarith) ht.1.le)]
        refine pow_le_pow_left₀ (zero_le) ?_ r
        rw [show (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht.1).2 hk)
      have hrt : t ^ (-(r : ℝ)) = ((2 * s) ^ r)⁻¹ * (2 * s / t) ^ r := by
        rw [Real.rpow_neg ht.1.le, Real.rpow_natCast, div_pow, ← mul_div_assoc,
          inv_mul_cancel₀ (by positivity), one_div]
      rw [hrt, ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul_right (hG.trans (mul_le_mul_left hpow _)) _
    have hcq : (ENNReal.ofReal (((2 * s) ^ r)⁻¹) * modSm r u P s) ^ q ≠ 0 := by
      intro h0
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hne) h1
      · linarith
    have hinf : ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal t⁻¹ = ⊤ := by
      by_contra hfin
      have hI : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 0 s) volume := by
        refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc
          (fun t ht => inv_nonneg.2 ht.1.le))]
        exact lt_top_iff_ne_top.2 hfin
      rcases intervalIntegrable_inv_iff.1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2 hI) with h | h
      · exact hs.ne h
      · exact h Set.left_mem_uIcc
    apply hint
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = (ENNReal.ofReal (((2 * s) ^ r)⁻¹) * modSm r u P s) ^ q
          * ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal t⁻¹ := by
          rw [hinf, ENNReal.mul_top hcq]
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) s, (ENNReal.ofReal (((2 * s) ^ r)⁻¹) * modSm r u P s) ^ q
          * ENNReal.ofReal t⁻¹ :=
          (lintegral_const_mul _ measurable_inv.ennreal_ofReal).symm
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) s,
          (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u P t) ^ q * ENNReal.ofReal t⁻¹ :=
          setLIntegral_mono' measurableSet_Ioc
            (fun t ht => mul_le_mul_left (ENNReal.rpow_le_rpow (hc t ht) (by linarith)) _)
      _ ≤ _ := lintegral_mono_set Set.Ioc_subset_Ioi_self
  have hfd0 : ∀ h : EuclideanSpace ℝ (Fin d), D h r u =ᵐ[volume] 0 := by
    intro h
    have h1 : eLpNorm (fdiff r h u) P volume = 0 :=
      nonpos_iff_eq_zero.1 ((hωle h (‖h‖ + 1) (by linarith)).trans
        (hω0 _ (by positivity)).le)
    rw [Dfd] at h1
    exact (eLpNorm_eq_zero_iff (hMem h r).1 hP0).1 h1
  -- an L^p function invariant under a nonzero translation vanishes
  have per : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, MemLp v P volume →
      ∀ h : EuclideanSpace ℝ (Fin d), h ≠ 0 →
      (∀ᵐ x ∂volume, v (x + h) = v x) → v =ᵐ[volume] 0 := by
    intro v hv h hh hper
    have hit : ∀ n : ℕ, ∀ᵐ x ∂volume, v (x + (n : ℝ) • h) = v x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : ∀ᵐ x ∂volume, v (x + (n : ℝ) • h + h) = v (x + (n : ℝ) • h) :=
          (measurePreserving_add_right volume ((n : ℝ) • h)).quasiMeasurePreserving.ae hper
        filter_upwards [h1, ih] with x hx1 hx2
        rw [← hx2, ← hx1]
        congr 1
        push_cast
        rw [add_smul, one_smul, add_assoc]
    have hφm : AEMeasurable (fun x => ‖v x‖ₑ ^ P.toReal) volume := hv.1.enorm.pow_const _
    have hφfin : ∫⁻ x, ‖v x‖ₑ ^ P.toReal ∂volume < ⊤ :=
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hP0 hPtop hv.2
    have hhpos : 0 < ‖h‖ := norm_pos_iff.2 hh
    have htr : ∀ (n : ℕ) (R : ℝ), ∫⁻ x in Metric.ball ((n : ℝ) • h) R, ‖v x‖ₑ ^ P.toReal
        = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖v x‖ₑ ^ P.toReal := by
      intro n R
      have hpre : (fun x => x + (n : ℝ) • h) ⁻¹' Metric.ball ((n : ℝ) • h) R
          = Metric.ball 0 R := by
        ext y
        simp [Metric.mem_ball, dist_eq_norm]
      have e1 := (measurePreserving_add_right volume ((n : ℝ) • h)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addRight ((n : ℝ) • h)).measurableEmbedding
        (fun x => ‖v x‖ₑ ^ P.toReal) (Metric.ball ((n : ℝ) • h) R)
      rw [hpre] at e1
      rw [← e1]
      exact lintegral_congr_ae (ae_restrict_of_ae ((hit n).mono (fun x hx => by simp only [hx])))
    have hball : ∀ R : ℕ,
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖v x‖ₑ ^ P.toReal = 0 := by
      intro R
      by_contra hI
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * (R : ℝ) / ‖h‖)
      have hM' : 2 * (R : ℝ) < M * ‖h‖ := (div_lt_iff₀ hhpos).1 hM
      have hN : ∀ N : ℕ, (N : ℝ≥0∞) *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖v x‖ₑ ^ P.toReal
          ≤ ∫⁻ x, ‖v x‖ₑ ^ P.toReal ∂volume := by
        intro N
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
            (fun i => Metric.ball (((i * M : ℕ) : ℝ) • h) R) := by
          intro i _ j _ hij
          show Disjoint (Metric.ball (((i * M : ℕ) : ℝ) • h) R)
            (Metric.ball (((j * M : ℕ) : ℝ) • h) R)
          apply Metric.ball_disjoint_ball
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          have hij' : (M : ℝ) ≤ |((i * M : ℕ) : ℝ) - ((j * M : ℕ) : ℝ)| := by
            push_cast
            rcases lt_or_gt_of_ne hij with h1 | h1
            · have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h1
              have h3 := mul_le_mul_of_nonneg_right h2 hM0
              rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
              nlinarith
            · have h2 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h1
              have h3 := mul_le_mul_of_nonneg_right h2 hM0
              rw [abs_of_nonneg (by nlinarith)]
              nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hij' (norm_nonneg h)]
        calc (N : ℝ≥0∞) *
            ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖v x‖ₑ ^ P.toReal
            = ∑ i ∈ Finset.range N,
              ∫⁻ x in Metric.ball (((i * M : ℕ) : ℝ) • h) R, ‖v x‖ₑ ^ P.toReal := by
              rw [Finset.sum_congr rfl (fun i _ => htr (i * M) R), Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
          _ = ∫⁻ x in ⋃ i ∈ Finset.range N, Metric.ball (((i * M : ℕ) : ℝ) • h) R,
              ‖v x‖ₑ ^ P.toReal :=
              (lintegral_biUnion_finset hdisj (fun i _ => Metric.isOpen_ball.measurableSet) _).symm
          _ ≤ ∫⁻ x, ‖v x‖ₑ ^ P.toReal ∂volume := setLIntegral_le_lintegral _ _
      obtain ⟨N, hN'⟩ := ENNReal.exists_nat_mul_gt hI hφfin.ne
      exact absurd (hN N) (not_le.2 hN')
    have hae : ∀ᵐ x ∂volume, ‖v x‖ₑ ^ P.toReal = 0 := by
      have h1 : ∀ᵐ x ∂(volume.restrict (⋃ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n)),
          ‖v x‖ₑ ^ P.toReal = 0 :=
        (ae_restrict_iUnion_iff _ _).2 (fun n => (lintegral_eq_zero_iff' hφm.restrict).1 (hball n))
      rwa [Metric.iUnion_ball_nat, Measure.restrict_univ] at h1
    filter_upwards [hae] with x hx
    rw [ENNReal.rpow_eq_zero_iff] at hx
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · simpa using h1
    · linarith
  obtain ⟨h0, hh0⟩ : ∃ h0 : EuclideanSpace ℝ (Fin d), h0 ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.1 (by rw [finrank_euclideanSpace_fin]; exact hd)
  have key : ∀ i : ℕ, i ≤ r → D h0 (r - i) u =ᵐ[volume] 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact hfd0 h0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have e : r - i = (r - (i + 1)) + 1 := by omega
      rw [e] at h1
      apply per _ (hMem h0 _) h0 hh0
      filter_upwards [h1] with x hx
      rw [Pas] at hx
      exact sub_eq_zero.1 hx
  have hfin := key r le_rfl
  rw [Nat.sub_self, D0 h0 u] at hfin
  exact hfin
