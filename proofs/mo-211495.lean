import OMAStatements.S_mo_211495
import Mathlib

/-!
Only `a < b` and the pointwise convergence of `G` matter. We modify `G` at a single moving
point `c N = a + (b - a) / (N + 2)` of `Ioo a b`, adding `N` there. Since `c` is injective,
each `x` equals `c N` for at most one `N`, so `H` eventually agrees with `G` at every point,
while the jump of size `N` between `c N` and `a` forces the variation on `Icc a b` to be at
least `N`.
-/

open Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_211495.main := by
  classical
  intro f a b x₀ _ _ _ _ _ hx₀ _ G hG
  have hab : a < b := hx₀.1.trans hx₀.2
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun N : ℕ => a + (b - a) / ((N : ℝ) + 2) := ⟨_, rfl⟩
  have hc_mem : ∀ N : ℕ, a < c N ∧ c N < b := by
    intro N
    have hN : (1 : ℝ) < (N : ℝ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h1 : 0 < (b - a) / ((N : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by linarith)
    have h2 : (b - a) / ((N : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hN
    simp only [hc]
    constructor <;> linarith
  have hc_inj : ∀ N M : ℕ, c N = c M → N = M := by
    intro N M h
    simp only [hc, add_right_inj] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h' : ((M : ℝ) + 2) = (N : ℝ) + 2 := mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') h
    have h'' : (N : ℝ) = M := by linarith
    exact_mod_cast h''
  have hev : ∀ x, ∀ᶠ N in atTop, c N ≠ x := by
    intro x
    by_cases h : ∃ M, c M = x
    · obtain ⟨M, hM⟩ := h
      filter_upwards [eventually_gt_atTop M] with N hN hcN
      exact hN.ne' (hc_inj N M (hcN.trans hM.symm))
    · exact Eventually.of_forall fun N hN => h ⟨N, hN⟩
  have P1 : ∀ x, ∀ᶠ N in atTop, ∀ d : Fin (2 * N + 1) → ℂ,
      (if x = c N then G N d a + (N : ℝ) else G N d x) = G N d x :=
    fun x => (hev x).mono fun N hN _ => if_neg (Ne.symm hN)
  refine ⟨fun N d x => if x = c N then G N d a + (N : ℝ) else G N d x, P1, fun x => ?_, ?_⟩
  · exact (hG x).congr' ((P1 x).mono fun N hN => (hN _).symm)
  · rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    filter_upwards [eventually_gt_atTop n] with N hN
    have hca := hc_mem N
    have hcmem : c N ∈ Icc a b := ⟨hca.1.le, hca.2.le⟩
    have hamem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have key : edist
        ((fun x => if x = c N then G N (OMA.S_mo_211495.data f N) a + (N : ℝ)
          else G N (OMA.S_mo_211495.data f N) x) (c N))
        ((fun x => if x = c N then G N (OMA.S_mo_211495.data f N) a + (N : ℝ)
          else G N (OMA.S_mo_211495.data f N) x) a) = (N : ENNReal) := by
      show edist (if c N = c N then _ else _) (if a = c N then _ else _) = _
      rw [if_pos rfl, if_neg hca.1.ne, edist_dist, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (Nat.cast_lt.mpr hN).trans_le (key.symm.le.trans (eVariationOn.edist_le
      (fun x => if x = c N then G N (OMA.S_mo_211495.data f N) a + (N : ℝ)
          else G N (OMA.S_mo_211495.data f N) x) hcmem hamem))
