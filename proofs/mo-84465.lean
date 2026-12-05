import OMAStatements.S_mo_84465
import Mathlib

/-!
The statement is false. Take `E = ℝ`, Lebesgue measure, the harmonic potential `V x = x ^ 2`,
the slit plane as `U` and the principal square root as the branch. For `h > 0` with `s = √h`,
the Gaussian `exp (-(c x ^ 2))` with `c * s = 1 / 2` is an eigenfunction with eigenvalue `s`,
so the branch gives the real eigenvalue `√h`. An expansion of order `0` would give
`|√h - a 0| ≤ C h` for small `h`; comparing `h = t ^ 2` and `h = (2 t) ^ 2` gives `t ≤ 5 C t ^ 2`,
which fails for small `t > 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro H
  have hbr : ∀ h : ℝ, 0 < h → (h : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt h : ℝ) : ℂ) := by
    intro h hh
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hh.le]
    norm_num
  have hV : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := by fun_prop
  have hconf : ∀ R : ℝ, ∃ r : ℝ, ∀ x : ℝ, r ≤ ‖x‖ → R ≤ x ^ 2 := by
    intro R
    refine ⟨|R| + 1, fun x hx => ?_⟩
    rw [Real.norm_eq_abs] at hx
    nlinarith [abs_nonneg R, le_abs_self R, sq_abs x, abs_nonneg x]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) Complex.slitPlane :=
    fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt
  have heig : ∀ h : ℝ, 0 < h → ∃ e : ℝ, (fun z : ℂ => z ^ (1 / 2 : ℂ)) (h : ℂ) = (e : ℂ) ∧
      OMA.S_mo_84465.IsEigenvalue MeasureTheory.volume (fun x : ℝ => x ^ 2) h e := by
    intro h hh
    refine ⟨Real.sqrt h, hbr h hh, ?_⟩
    have hs0 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    have hss : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
    generalize Real.sqrt h = s at hs0 hss ⊢
    obtain ⟨c, hcs⟩ : ∃ c : ℝ, c * s = 1 / 2 := ⟨1 / (2 * s), by
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by norm_num)]; ring⟩
    have hc : 0 < c := by nlinarith
    have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(c * y ^ 2)))
        (Real.exp (-(c * x ^ 2)) * (-(c * (2 * x)))) x := by
      intro x
      have := (((hasDerivAt_pow 2 x).const_mul c).neg).exp
      exact this.congr_deriv (by norm_num)
    have hD1 : deriv (fun y : ℝ => Real.exp (-(c * y ^ 2))) =
        fun y => Real.exp (-(c * y ^ 2)) * (-(c * (2 * y))) := by
      funext y; exact (hd1 y).deriv
    have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(c * y ^ 2)) * (-(c * (2 * y))))
        (Real.exp (-(c * x ^ 2)) * (-(c * (2 * x))) * (-(c * (2 * x))) +
          Real.exp (-(c * x ^ 2)) * (-(c * (2 * 1)))) x :=
      fun x => (hd1 x).mul ((((hasDerivAt_id' x).const_mul 2).const_mul c).neg)
    have hexp : ∀ x : ℝ, Real.exp (-(2 * c) * x ^ 2) = Real.exp (-(c * x ^ 2)) ^ 2 := by
      intro x; rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
    refine ⟨fun x => Real.exp (-(c * x ^ 2)), ?_, ?_, ?_, ?_, ?_⟩
    · intro hu
      have := congrFun hu 0
      simp at this
    · fun_prop
    · show MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(c * x ^ 2)) ^ 2) MeasureTheory.volume
      have e : (fun x : ℝ => Real.exp (-(c * x ^ 2)) ^ 2) =
          fun x : ℝ => Real.exp (-(2 * c) * x ^ 2) := by
        funext x; rw [hexp]
      rw [e]
      exact integrable_exp_neg_mul_sq (by positivity)
    · show MeasureTheory.Integrable (fun x : ℝ => (x ^ 2 * Real.exp (-(c * x ^ 2))) ^ 2)
        MeasureTheory.volume
      have e : (fun x : ℝ => (x ^ 2 * Real.exp (-(c * x ^ 2))) ^ 2) =
          fun x : ℝ => x ^ (4 : ℝ) * Real.exp (-(2 * c) * x ^ 2) := by
        funext x; rw [Real.rpow_ofNat, hexp]; ring
      rw [e]
      exact integrable_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)
    · intro x
      show -h * (Laplacian.laplacian (fun y : ℝ => Real.exp (-(c * y ^ 2)))) x +
          x ^ 2 * Real.exp (-(c * x ^ 2)) = s * Real.exp (-(c * x ^ 2))
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
        hD1, (hd2 x).deriv]
      linear_combination (2 * (-(x ^ 2 * Real.exp (-(c * x ^ 2)) * (2 * c * s + 1)) +
          s * Real.exp (-(c * x ^ 2)))) * hcs +
        (4 * c ^ 2 * x ^ 2 * Real.exp (-(c * x ^ 2)) - 2 * c * Real.exp (-(c * x ^ 2))) * hss
  obtain ⟨a, ha⟩ := H ℝ MeasureTheory.volume (fun x : ℝ => x ^ 2) Complex.slitPlane
    (fun z : ℂ => z ^ (1 / 2 : ℂ)) hV hconf Complex.isOpen_slitPlane Complex.zero_notMem_slitPlane
    (fun h hh => Complex.ofReal_mem_slitPlane.2 hh) hdiff heig
  obtain ⟨C, δ, hC, hδ, hb⟩ := ha 0
  have key : ∀ t : ℝ, 0 < t → t ^ 2 < δ → |t - a 0| ≤ C * t ^ 2 := by
    intro t ht htδ
    have := hb (t ^ 2) (by positivity) htδ
    rw [hbr _ (by positivity), Complex.ofReal_re, Real.sqrt_sq ht.le] at this
    simpa using this
  have hm : 0 < min (1 / (5 * C + 1)) (Real.sqrt δ) :=
    lt_min (by positivity) (Real.sqrt_pos.mpr hδ)
  have hm1 := min_le_left (1 / (5 * C + 1)) (Real.sqrt δ)
  have hm2 := min_le_right (1 / (5 * C + 1)) (Real.sqrt δ)
  set m := min (1 / (5 * C + 1)) (Real.sqrt δ)
  have hsd := Real.sq_sqrt hδ.le
  have hsd0 := Real.sqrt_nonneg δ
  have ht : 0 < m / 3 := div_pos hm (by norm_num)
  have hmm := mul_le_mul hm2 hm2 hm.le hsd0
  have k1 := key (m / 3) ht (by nlinarith)
  have k2 := key (2 * (m / 3)) (by linarith) (by nlinarith)
  have h5 : (5 * C + 1) * (m / 3) < 1 := by
    rw [le_div_iff₀ (by positivity)] at hm1
    nlinarith
  obtain ⟨k1, -⟩ := abs_le.mp k1
  obtain ⟨-, k2⟩ := abs_le.mp k2
  nlinarith [mul_lt_mul_of_pos_right h5 ht]
