import OMAStatements.S_mo_511033
import Mathlib

/-!
At `(x₀, y₀)`, expand `b x y - b x₀ y₀ = b (x - x₀) (y - y₀) + b x₀ (y - y₀) + b (x - x₀) y₀`,
bound each term with the seminorm estimate, and squeeze: the bound is continuous and vanishes
at `(x₀, y₀)`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ hb
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  have h1 : Continuous (fun p : E × F => P (p.1 - x₀)) :=
    hP.comp (continuous_fst.sub continuous_const)
  have h2 : Continuous (fun p : E × F => Q (p.2 - y₀)) :=
    hQ.comp (continuous_snd.sub continuous_const)
  have hg : Continuous (fun p : E × F =>
      P (p.1 - x₀) * Q (p.2 - y₀) + P x₀ * Q (p.2 - y₀) + P (p.1 - x₀) * Q y₀) :=
    ((h1.mul h2).add (continuous_const.mul h2)).add (h1.mul continuous_const)
  have hg0 := hg.tendsto (x₀, y₀)
  simp only [sub_self, map_zero, mul_zero, zero_mul, add_zero] at hg0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hg0
  obtain ⟨x, y⟩ := p
  show ‖b x y - b x₀ y₀‖ ≤ P (x - x₀) * Q (y - y₀) + P x₀ * Q (y - y₀) + P (x - x₀) * Q y₀
  have e : b x y - b x₀ y₀ = b (x - x₀) (y - y₀) + b x₀ (y - y₀) + b (x - x₀) y₀ := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [e]
  linarith [norm_add_le (b (x - x₀) (y - y₀) + b x₀ (y - y₀)) (b (x - x₀) y₀),
    norm_add_le (b (x - x₀) (y - y₀)) (b x₀ (y - y₀)), hb (x - x₀) (y - y₀), hb x₀ (y - y₀),
    hb (x - x₀) y₀]
