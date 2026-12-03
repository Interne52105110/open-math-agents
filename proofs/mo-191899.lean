import OMAStatements.S_mo_191899
import Mathlib

/-!
H n is Mathlib's harmonic number, so eulerGamma is Mathlib's Euler-Mascheroni constant g > 0,
and log n + g < H n for n ≥ 1. With L = log n + g: the weakened bound gives
sigma n < exp g * n * log L + L, while exp (H n) > n * exp g and log (H n) > log L > 0;
conversely log (log n) ≤ log L turns Robin's bound into the weakened one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191899.main := by
  have hH : ∀ n : ℕ, OMA.S_mo_191899.H n = (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_191899.H]
    | succ n ih =>
      simp only [OMA.S_mo_191899.H] at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, harmonic_succ, Rat.cast_add,
        Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlim : Filter.Tendsto (fun n : ℕ => OMA.S_mo_191899.H n - Real.log n) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := by
    have hf : (fun n : ℕ => OMA.S_mo_191899.H n - Real.log n)
        = fun n : ℕ => (harmonic n : ℝ) - Real.log n := funext fun n => by rw [hH]
    rw [hf]
    exact Real.tendsto_harmonic_sub_log
  have hg : OMA.S_mo_191899.eulerGamma = Real.eulerMascheroniConstant := hlim.limUnder_eq
  have hgpos : 0 < OMA.S_mo_191899.eulerGamma := by
    rw [hg]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlt : ∀ n : ℕ, 1 ≤ n →
      Real.log n + OMA.S_mo_191899.eulerGamma < OMA.S_mo_191899.H n := by
    intro n hn
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    rw [Real.eulerMascheroniSeq', if_neg (by omega)] at h
    rw [hg, hH]
    linarith
  have key : ∀ n : ℕ, 1 < Real.log (Real.log n) →
      0 < (n : ℝ) ∧ 0 < Real.log n ∧
      Real.log (Real.log n) < Real.log (Real.log n + OMA.S_mo_191899.eulerGamma) ∧
      Real.log n + OMA.S_mo_191899.eulerGamma < OMA.S_mo_191899.H n := by
    intro n h
    have h0 := Real.log_natCast_nonneg n
    have hl1 : 1 < Real.log n := by
      by_contra hc
      rw [not_lt] at hc
      have := Real.log_nonpos h0 hc
      linarith
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Nat.cast_zero, Real.log_zero] at hl1
      linarith)
    refine ⟨Nat.cast_pos.mpr hn1, by linarith, ?_, hlt n hn1⟩
    exact Real.log_lt_log (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · intro n h W
    obtain ⟨hn, hln, hLL, hLH⟩ := key n h
    unfold OMA.S_mo_191899.weakened at W
    unfold OMA.S_mo_191899.lagarias
    have hlogL : 0 < Real.log (Real.log n + OMA.S_mo_191899.eulerGamma) := by linarith
    have hD : 0 < (n : ℝ) * Real.log (Real.log n + OMA.S_mo_191899.eulerGamma) :=
      mul_pos hn hlogL
    rw [div_lt_iff₀ hD, add_mul, div_mul_cancel₀ _ hD.ne'] at W
    have hexp : (n : ℝ) * Real.exp OMA.S_mo_191899.eulerGamma < Real.exp (OMA.S_mo_191899.H n) := by
      rw [← Real.exp_log hn, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr hLH
    have hlog : Real.log (Real.log n + OMA.S_mo_191899.eulerGamma)
        < Real.log (OMA.S_mo_191899.H n) := Real.log_lt_log (by linarith) hLH
    have hprod := mul_lt_mul'' hexp hlog (by positivity) hlogL.le
    linarith
  · intro n h R
    obtain ⟨hn, hln, hLL, hLH⟩ := key n h
    unfold OMA.S_mo_191899.robin at R
    unfold OMA.S_mo_191899.weakened
    have hs : 0 ≤ OMA.S_mo_191899.sigma n :=
      Finset.sum_nonneg (fun d _ => Nat.cast_nonneg d)
    have hD1 : 0 < (n : ℝ) * Real.log (Real.log n) := mul_pos hn (by linarith)
    have hle : OMA.S_mo_191899.sigma n /
        ((n : ℝ) * Real.log (Real.log n + OMA.S_mo_191899.eulerGamma))
        ≤ OMA.S_mo_191899.sigma n / ((n : ℝ) * Real.log (Real.log n)) :=
      div_le_div_of_nonneg_left hs hD1 (mul_le_mul_of_nonneg_left hLL.le hn.le)
    have hpos : 0 < (Real.log n + OMA.S_mo_191899.eulerGamma) /
        ((n : ℝ) * Real.log (Real.log n + OMA.S_mo_191899.eulerGamma)) :=
      div_pos (by linarith) (mul_pos hn (by linarith))
    linarith
