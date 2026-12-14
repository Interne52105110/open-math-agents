import OMAStatements.S_mo_139449
import Mathlib

/-!
Multiplying the punctured limit by x recovers the vanishing difference.
The traces agree on open half intervals, so their second derivatives agree there too.
-/

open Set Filter Topology OMA.S_mo_139449 in
theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  have limits : ∀ f g₀ g₁, IsMixedSolution f g₀ g₁ →
      Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
      Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0)) := by
    rintro f g₀ g₁ ⟨hc, _, hl, h₀, h₁⟩
    have aux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        Tendsto (deriv (deriv (fun y => f y t))) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
      obtain ⟨a, ha⟩ := (hl t ht).2
      have hx : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have hf : Tendsto (fun x => f x t) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
        apply (hc (0,t) ⟨by constructor <;> norm_num, ht⟩).tendsto.comp
          (f := fun x : ℝ => (x,t))
        refine tendsto_nhdsWithin_iff.mpr ⟨hx.prodMk_nhds tendsto_const_nhds, ?_⟩
        filter_upwards [hx.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1))] with x h using ⟨h, ht⟩
      have h := (ha.mul hx).add hf
      rw [mul_zero, zero_add] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with x hne
      dsimp
      rw [div_mul_cancel₀ _ (show x ≠ 0 from hne), sub_add_cancel]
    constructor
    · rw [← h₀ 0 (by simp)]
      apply ((aux 0 (by simp)).mono_left (nhdsGT_le_nhdsNE 0)).congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx hy
      have he : (fun y => f y 0) =ᶠ[𝓝 x] g₀ := by
        filter_upwards [Ioo_mem_nhds (show 0 < x from hx) (show x < 1 from hy)] with y h using h₀ y ⟨h.1.le, h.2.le⟩
      exact he.deriv.deriv.eq_of_nhds
    · rw [← h₁ 0 (by simp)]
      apply ((aux 1 (by simp)).mono_left (nhdsLT_le_nhdsNE 0)).congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx hy
      have he : (fun y => f y 1) =ᶠ[𝓝 x] g₁ := by
        filter_upwards [Ioo_mem_nhds (show -1 < x from hy) (show x < 0 from hx)] with y h using h₁ y ⟨h.1.le, h.2.le⟩
      exact he.deriv.deriv.eq_of_nhds
  refine ⟨limits, ?_⟩
  rintro g ⟨f, hf⟩
  have h := (limits f g _ hf).2
  have hz : Tendsto (deriv (deriv (fun _ : ℝ => (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    simp
  exact one_ne_zero (tendsto_nhds_unique h hz)
