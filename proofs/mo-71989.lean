import OMAStatements.S_mo_71989
import Mathlib

/-!
A projectile with unit horizontal velocity obeys the rail equation with zero reaction.
At the apex its acceleration is vertical while its velocity is horizontal.
-/

open OMA.S_mo_71989 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71989.main) := by
  intro h
  let γ : Curve := ![fun t => t, fun _ => 0, fun t => -(t^2)/2]
  have hv : ∀ t, velocity γ t = ![1, 0, -t] := by
    intro t
    funext i
    fin_cases i <;> simp [velocity, γ, deriv_div_const]
    ring
  have ha : ∀ t, acceleration γ t = gravity := by
    intro t
    funext i
    unfold acceleration
    simp only [hv]
    fin_cases i <;> simp [gravity]
  have hs : ∀ i, ContDiffOn ℝ ⊤ (γ i) Set.univ := by
    intro i
    fin_cases i
    · change ContDiffOn ℝ ⊤ (fun t : ℝ => t) Set.univ
      fun_prop
    · change ContDiffOn ℝ ⊤ (fun _ : ℝ => (0 : ℝ)) Set.univ
      fun_prop
    · change ContDiffOn ℝ ⊤ (fun t : ℝ => -(t^2)/2) Set.univ
      fun_prop
  have hn : ∀ t ∈ (Set.univ : Set ℝ), velocity γ t ≠ 0 := by
    intro t _ he
    rw [hv] at he
    have hh := congrFun he 0
    norm_num at hh
  have hr : RailLaw Set.univ γ := by
    intro t _
    refine ⟨0, by simp [dot], ?_⟩
    simp [ha]
  have hp := (h Set.univ γ isOpen_univ inferInstance Set.univ_nonempty hs hn).2 hr
  have he := hp 0 (Set.mem_univ _) 2
  rw [ha, hv] at he
  change (-1 : ℝ) = _ * (-0) at he
  norm_num at he
