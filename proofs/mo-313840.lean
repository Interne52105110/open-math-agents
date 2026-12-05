import OMAStatements.S_mo_313840
import Mathlib

/-!
The statement is false: take `U = 1`, `m = ω = 1`, `V₀ = 0`. At the corner `x = 1`, `t = 0` the
boundary condition `u 1 t = 0` on `[0, T]` forces the time derivative of `u 1` within `[0, T]` to
vanish, and the initial condition `P y 0 = 0` on `[0, 1]` forces the space derivative of `P · 0`
within `[0, 1]` to vanish, so the first equation would read `0 + 0 = 1 * 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313840.main) := by
  intro h
  obtain ⟨T, hT, u, P, V, hall⟩ := h (fun _ => 1) contDiff_const 1 1 0 one_pos one_pos
  dsimp only at hall
  obtain ⟨h1, h2, h3, -⟩ := hall
  have hX1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  obtain ⟨-, -, -, -, heq, -⟩ := h1 1 hX1 0 hI0
  have hu : derivWithin (u 1) (Set.Icc (0 : ℝ) T) 0 = 0 := by
    have e : Set.EqOn (u 1) (fun _ => (0 : ℝ)) (Set.Icc (0 : ℝ) T) :=
      fun t ht => (h3 t ht).2.2.1
    rw [derivWithin_congr e (e hI0)]
    simp
  have hP : derivWithin (fun y => P y 0) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    have e : Set.EqOn (fun y => P y 0) (fun _ => (0 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
      fun y hy => (h2 y hy).2
    rw [derivWithin_congr e (e hX1)]
    simp
  rw [hu, hP] at heq
  norm_num at heq
