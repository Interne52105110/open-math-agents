import OMAStatements.S_mo_96347

/-!
Induction on `n`. The weights are positive, `weights (n+1)` is the concatenation of the weights
scaled by `1 - p` and by `p`, the entropy of a concatenation is the sum of the entropies, and for
a list `l` of positive reals `entropy (c • l) = -(c log c) * sum l + c * entropy l`.
-/

open OMA.S_mo_96347

namespace MO96347

theorem entropy_append (l1 l2 : List ℝ) : entropy (l1 ++ l2) = entropy l1 + entropy l2 := by
  induction l1 with
  | nil => simp [entropy]
  | cons x xs ih =>
    simp only [List.cons_append, entropy]
    rw [ih]
    ring

theorem sum_map_mul (c : ℝ) (l : List ℝ) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem entropy_map (c : ℝ) (hc : 0 < c) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    entropy (l.map (c * ·)) = -(c * Real.log c) * l.sum + c * entropy l := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx : 0 < x := hl x List.mem_cons_self
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, entropy, List.sum_cons]
    rw [ih', Real.log_mul hc.ne' hx.ne']
    ring

theorem weights_pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) : ∀ n, ∀ x ∈ weights p n, 0 < x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [weights, List.mem_singleton] at hx
    rw [hx]
    exact one_pos
  | succ n ih =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos (by linarith) (ih y hy)
    · exact mul_pos hp (ih y hy)

end MO96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero =>
    constructor
    · simp [weights]
    · simp [weights, entropy]
  | succ n ih =>
    obtain ⟨hs, he⟩ := ih
    have hpos := MO96347.weights_pos p hp hp' n
    have h1p : 0 < 1 - p := by linarith
    constructor
    · show (((weights p n).map ((1 - p) * ·)) ++ ((weights p n).map (p * ·))).sum = 1
      rw [List.sum_append, MO96347.sum_map_mul, MO96347.sum_map_mul, hs]
      ring
    · show entropy (((weights p n).map ((1 - p) * ·)) ++ ((weights p n).map (p * ·)))
        = ((n + 1 : ℕ) : ℝ) * (-(p * Real.log p + (1 - p) * Real.log (1 - p)))
      rw [MO96347.entropy_append, MO96347.entropy_map _ h1p _ hpos,
        MO96347.entropy_map _ hp _ hpos, hs, he]
      push_cast
      ring
