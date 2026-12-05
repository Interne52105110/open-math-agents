import OMAStatements.S_mo_486745
import Mathlib

/-!
Let y s = F (ρ s) - F π and v s = exp s • y s. Then v' s = exp s • (F (Q (ρ s)) - F π), whose norm
is at most γ ‖v s‖ by the contraction and Q π = π. Gronwall gives ‖v t‖ ≤ ‖v 0‖ exp (γ t),
hence ‖y t‖ ≤ ‖y 0‖ exp ((γ - 1) t).
-/

open OMA.S_mo_486745 in
theorem OMA.solution : type_of% @OMA.S_mo_486745.main := by
  intro Q ρ π γ _ _ hQ hπ hd t ht
  have hz : ∀ s, ‖F (Q (ρ s)) - F π‖ ≤ γ * ‖F (ρ s) - F π‖ := by
    intro s
    have h := hQ (ρ s) π
    rw [hπ] at h
    exact h
  have hv : ∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt (fun u => Real.exp u • (F (ρ u) - F π))
      (Real.exp s • (F (Q (ρ s)) - F π)) (Set.Ici 0) s := by
    intro s hs
    have h1 := ((Real.hasDerivAt_exp s).hasDerivWithinAt (s := Set.Ici 0)).smul
      ((hd s hs).sub_const (F π))
    exact h1.congr_deriv (by rw [← smul_add, sub_add_sub_cancel])
  have hg : ‖Real.exp t • (F (ρ t) - F π)‖ ≤ gronwallBound ‖F (ρ 0) - F π‖ γ 0 (t - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le (f := fun u => Real.exp u • (F (ρ u) - F π))
      (f' := fun s => Real.exp s • (F (Q (ρ s)) - F π)) (δ := ‖F (ρ 0) - F π‖) (K := γ)
      (ε := 0) (a := 0) (b := t)
      (fun x hx => ((hv x hx.1).continuousWithinAt).mono Set.Icc_subset_Ici_self)
      (fun x hx => (hv x hx.1).mono (Set.Ici_subset_Ici.2 hx.1))
      (by simp)
      (fun x _ => by
        show ‖Real.exp x • (F (Q (ρ x)) - F π)‖ ≤ γ * ‖Real.exp x • (F (ρ x) - F π)‖ + 0
        rw [add_zero, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        nlinarith [hz x, Real.exp_pos x])
      t ⟨ht, le_refl t⟩
  rw [gronwallBound_ε0, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)] at hg
  show ‖F (ρ t) - F π‖ ≤ ‖F (ρ 0) - F π‖ * Real.exp ((γ - 1) * t)
  have he : Real.exp ((γ - 1) * t) * Real.exp t = Real.exp (γ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos t)
  rw [mul_comm (Real.exp t) (‖F (ρ 0) - F π‖ * Real.exp ((γ - 1) * t)), mul_assoc, he]
  exact hg
