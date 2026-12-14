import OMAStatements.S_mo_246798
import Mathlib

/-!
Take identity operators with a point mass at zero. At one, the second
representative may be changed to successive differences of squares.
Its averages are the natural numbers, contradicting convergence.
-/

open OMA.S_mo_246798 MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  intro h
  let μ : Measure ℕ := Measure.dirac 0
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let T : PositiveDS μ := ⟨LinearMap.id, fun _ hf => hf, fun _ _ _ => le_rfl⟩
  let X : ℕ → ℂ := fun _ => 1
  have hx : MemLp X 1 μ := memLp_const _
  have horb : OrbitRep T X (fun _ => X) := by
    refine ⟨hx, rfl, fun k => ?_⟩
    change X =ᵐ[μ] ((id^[k] (hx.toLp X) : Lp ℂ 1 μ) : ℕ → ℂ)
    rw [Function.iterate_id]
    exact hx.coeFn_toLp.symm
  obtain ⟨S, _, hS, hlim⟩ := h ℕ μ T 2 (by norm_num) X (memLp_const _) _ horb
  obtain ⟨x, hxs⟩ := MeasureTheory.nonempty_of_measure_ne_zero
    (show μ S ≠ 0 by rw [hS]; exact one_ne_zero)
  let f : ℕ → ℂ := fun k => (k : ℂ) ^ 2
  let G : ℕ → ℕ → ℂ := fun k y => if y = 0 then 1 else f (k+1) - f k
  have hg : OrbitRep T X G := by
    refine ⟨hx, by funext y; simp [G, X, f], fun k => ?_⟩
    apply Filter.EventuallyEq.trans (g := X)
    · simp [μ, ae_dirac_eq, Filter.EventuallyEq, G, X]
    · change X =ᵐ[μ] ((id^[k] (hx.toLp X) : Lp ℂ 1 μ) : ℕ → ℂ)
      rw [Function.iterate_id]
      exact hx.coeFn_toLp.symm
  obtain ⟨c, hc⟩ := hlim ℕ μ T X (memLp_const _) G hg x hxs 1
  have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (nhds c) := by
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [X, G, one_ne_zero, ↓reduceIte, one_mul, Finset.sum_range_sub f]
    simp [f, sq, Nat.ne_of_gt hn]
  have hr := (Complex.continuous_re.tendsto c).comp hn
  obtain ⟨n, hn₁, hn₂⟩ := ((hr.eventually (gt_mem_nhds (lt_add_one c.re))).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (c.re + 1)))).exists
  exact (not_lt_of_ge hn₂) (by simpa using hn₁)
