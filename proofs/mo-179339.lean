import OMAStatements.S_mo_179339
import Mathlib

/-!
Counterexample: s = univ, t = (-π/2, π/2), f = arctan, g = tan. Arctan is continuous, bounded
by π/2 and 1-Lipschitz (so its second difference is at most 2|h|), C^1 with nonzero derivative,
but tan is unbounded on t, so it is not in the Zygmund class there.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179339.main) := by
  intro hmain
  have lip : ∀ a b : ℝ, |Real.arctan a - Real.arctan b| ≤ |a - b| := by
    intro a b
    have key := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := Real.arctan) (C := 1)
      (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt)
      (fun x _ => by
        rw [(Real.hasDerivAt_arctan x).deriv, Real.norm_eq_abs]
        have hp : 0 < 1 + x ^ 2 := by positivity
        rw [abs_of_pos (by positivity), div_le_one hp]
        nlinarith [sq_nonneg x])
      (Set.mem_univ b) (Set.mem_univ a)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at key
    exact key
  have zyg : OMA.S_mo_179339.ZygmundOne Set.univ Real.arctan := by
    refine ⟨Real.continuous_arctan.continuousOn,
      ⟨Real.pi / 2, fun x _ => abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le,
        (Real.arctan_lt_pi_div_two x).le⟩⟩, ⟨2, fun x h _ _ _ _ => ?_⟩⟩
    have h1 := lip (x + h) x
    have h2 := lip (x - h) x
    have e1 : x + h - x = h := by ring
    have e2 : x - h - x = -h := by ring
    rw [e1] at h1
    rw [e2, abs_neg] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨_, ⟨M, hM⟩, _⟩ := hmain Set.univ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    Real.arctan Real.tan isOpen_univ isOpen_Ioo
    (fun x _ => Real.arctan_mem_Ioo x) (fun x _ => Set.mem_univ _)
    (fun x _ => Real.tan_arctan x) (fun x hx => Real.arctan_tan hx.1 hx.2)
    Real.contDiff_arctan.contDiffOn
    (fun x _ => by
      rw [(Real.hasDerivAt_arctan x).deriv]
      positivity) zyg
  have hb := hM (Real.arctan (|M| + 1)) (Real.arctan_mem_Ioo _)
  rw [Real.tan_arctan] at hb
  linarith [le_abs_self (|M| + 1), le_abs_self M]
