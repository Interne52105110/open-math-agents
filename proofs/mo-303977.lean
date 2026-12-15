import OMAStatements.S_mo_303977
import Mathlib

/-!
Swapping the factors preserves cost, and the diagonal coupling has zero cost.
For point masses both coordinates are fixed almost everywhere, so the only
possible cost is the squared distance.
-/

open MeasureTheory OMA.S_mo_303977 in
theorem OMA.solution : type_of% @OMA.S_mo_303977.main := by
  intro X _ _ _ _
  let f : X × X → ENNReal := fun p => ENNReal.ofReal (dist p.1 p.2 ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  have swap (μ ν : Measure X) : wasserstein2 μ ν ≤ wasserstein2 ν μ := by
    unfold wasserstein2
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply le_sInf
    rintro c ⟨π, h₁, h₂, rfl⟩
    apply sInf_le
    refine ⟨π.map Prod.swap, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst measurable_swap]
      exact h₂
    · rw [Measure.map_map measurable_snd measurable_swap]
      exact h₁
    · rw [lintegral_map hf measurable_swap]
      exact lintegral_congr fun p => by simp [f, dist_comm]
  refine ⟨fun μ ν => le_antisymm (swap μ ν) (swap ν μ), ?_, ?_⟩
  · intro μ
    unfold wasserstein2
    have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
    suffices h : sInf {c : ENNReal | ∃ π : Measure (X × X),
        π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧ c = ∫⁻ p, f p ∂π} = 0 by
      rw [h, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    apply bot_unique
    apply sInf_le
    refine ⟨μ.map (fun x => (x, x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hd]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]
      exact Measure.map_id
    · rw [lintegral_map hf hd]
      simp [f]
  · intro x y
    have h : {c : ENNReal | ∃ π : Measure (X × X),
        π.map Prod.fst = Measure.dirac x ∧ π.map Prod.snd = Measure.dirac y ∧
        c = ∫⁻ p, f p ∂π} = {f (x, y)} := by
      ext c
      constructor
      · rintro ⟨π, h₁, h₂, rfl⟩
        have hx : ∀ᵐ p ∂π, p.1 = x := by
          have hcoord : ∀ᵐ z ∂π.map Prod.fst, z = x := by
            rw [h₁]
            simp
          exact ae_of_ae_map measurable_fst.aemeasurable hcoord
        have hy : ∀ᵐ p ∂π, p.2 = y := by
          have hcoord : ∀ᵐ z ∂π.map Prod.snd, z = y := by
            rw [h₂]
            simp
          exact ae_of_ae_map measurable_snd.aemeasurable hcoord
        have hu : π Set.univ = 1 := by
          have hm : π.map Prod.fst Set.univ = 1 := by rw [h₁]; simp
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hm
          exact hm
        change (∫⁻ p, f p ∂π) = f (x, y)
        calc
          _ = ∫⁻ _p, f (x, y) ∂π := lintegral_congr_ae (by
            filter_upwards [hx, hy] with p hp hq
            exact congrArg f (Prod.ext hp hq))
          _ = _ := by rw [lintegral_const, hu, mul_one]
      · intro hc
        change c = f (x, y) at hc
        subst c
        refine ⟨Measure.dirac (x, y), ?_, ?_, ?_⟩
        · rw [Measure.map_dirac (x, y)]
        · rw [Measure.map_dirac (x, y)]
        · rw [lintegral_dirac]
    unfold wasserstein2
    rw [h, csInf_singleton]
    change ENNReal.ofReal (dist x y ^ 2) ^ ((1 : ℝ) / 2) = _
    rw [ENNReal.ofReal_pow dist_nonneg, ← ENNReal.rpow_natCast_mul]
    norm_num
