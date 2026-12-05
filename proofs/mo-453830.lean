import OMAStatements.S_mo_453830
import Mathlib

/-!
Continuous functions are continuish trivially. Conversely, if `f` is discontinuous at `a`,
pick `x n → a` with `x n ≠ a` and `ε ≤ |f (x n) - f a|`, and let `K = {a} ∪ range x` (compact).
With the continuous operations `t ↦ infDist t K + a`, the constant `a` and
`(u, v) ↦ max (ε - |u - v|) 0 + a`, the sentence `∃ t, t ∈ K ∧ t ≠ a ∧ |g t - g a| < ε`
holds for every continuous `g` but fails for `f`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453830.main := by
  intro f
  constructor
  · intro hC
    by_contra hf
    rw [continuous_iff_continuousAt] at hf
    push Not at hf
    obtain ⟨a, ha⟩ := hf
    rw [Metric.continuousAt_iff] at ha
    push Not at ha
    obtain ⟨ε, hε, hbad⟩ := ha
    choose x hx1 hx2 using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
    have hxa : Filter.Tendsto x Filter.atTop (nhds a) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hx1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hxne : ∀ n, x n ≠ a := by
      intro n h
      have := hx2 n
      rw [h, dist_self] at this
      linarith
    obtain ⟨K, hK⟩ : ∃ K : Set ℝ, K = insert a (Set.range x) := ⟨_, rfl⟩
    have hcl : IsClosed K := hK ▸ hxa.isCompact_insert_range.isClosed
    have hne : K.Nonempty := ⟨a, hK ▸ Set.mem_insert a _⟩
    have hmem : ∀ t, t ∈ K ↔ Metric.infDist t K = 0 := fun t => hcl.mem_iff_infDist_zero hne
    let opK : OMA.S_mo_453830.BasicOp := ⟨1, fun v => Metric.infDist (v 0) K + a,
      ((Metric.continuous_infDist_pt K).comp (continuous_apply 0)).add continuous_const⟩
    let opA : OMA.S_mo_453830.BasicOp := ⟨0, fun _ => a, continuous_const⟩
    let opE : OMA.S_mo_453830.BasicOp := ⟨2, fun v => max (ε - |v 0 - v 1|) 0 + a,
      ((continuous_const.sub (((continuous_apply 0).sub (continuous_apply 1)).abs)).max
        continuous_const).add continuous_const⟩
    let σ : List OMA.S_mo_453830.BasicOp := [opK, opA, opE]
    let y : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) := .var (Sum.inr 0)
    let cA : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) :=
      .basic ⟨1, (by norm_num : 1 < 3)⟩ (fun j => Fin.elim0 j)
    let tK : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) :=
      .basic ⟨0, (by norm_num : 0 < 3)⟩ (fun _ => y)
    let gy : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) := .distinguished y
    let ga : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) := .distinguished cA
    let tE : OMA.S_mo_453830.Term σ (Sum (Fin 0) (Fin 1)) :=
      .basic ⟨2, (by norm_num : 2 < 3)⟩ (fun j => if (j : ℕ) = 0 then gy else ga)
    let body : OMA.S_mo_453830.Matrix σ (Sum (Fin 0) (Fin 1)) :=
      .and (.eq tK cA) (.and (.not (.eq y cA)) (.not (.eq tE cA)))
    let s : OMA.S_mo_453830.UESentence σ := ⟨0, 1, body⟩
    have hev : ∀ (g : ℝ → ℝ) (ρ : Sum (Fin 0) (Fin 1) → ℝ), body.eval g ρ ↔
        (Metric.infDist (ρ (Sum.inr 0)) K + a = a ∧ ¬ ρ (Sum.inr 0) = a ∧
          ¬ max (ε - |g (ρ (Sum.inr 0)) - g a|) 0 + a = a) := fun g ρ => Iff.rfl
    have hi : ∀ g : ℝ → ℝ, Continuous g → s.Holds g := by
      intro g hg xs
      have hgx := (hg.tendsto a).comp hxa
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hgx ε hε).exists
      have hN' : |g (x N) - g a| < ε := by
        rw [← Real.dist_eq]
        exact hN
      have hxK : x N ∈ K := hK ▸ Set.mem_insert_of_mem _ (Set.mem_range_self N)
      refine ⟨fun _ => x N, (hev g _).mpr ⟨?_, ?_, ?_⟩⟩
      · simp only [Sum.elim_inr]
        rw [(hmem _).mp hxK, zero_add]
      · simp only [Sum.elim_inr]
        exact hxne N
      · simp only [Sum.elim_inr]
        intro h
        have h2 := le_max_left (ε - |g (x N) - g a|) 0
        linarith
    have hii : ¬ s.Holds f := by
      intro h
      obtain ⟨y0, hy⟩ := h (fun i => Fin.elim0 i)
      obtain ⟨h1, h2, h3⟩ := (hev f _).mp hy
      simp only [Sum.elim_inr] at h1 h2 h3
      have hm : y0 0 ∈ K := (hmem _).mpr (by linarith)
      rw [hK] at hm
      rcases Set.mem_insert_iff.mp hm with h0 | ⟨n, hn⟩
      · exact h2 h0
      · apply h3
        rw [← hn]
        have := hx2 n
        rw [Real.dist_eq] at this
        rw [max_eq_right (by linarith), zero_add]
    exact hii (hC σ s hi)
  · intro hf σ s hs
    exact hs f hf
