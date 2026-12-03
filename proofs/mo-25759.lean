import OMAStatements.S_mo_25759
import Mathlib

/-!
The logistic function is injective, so the hypothesis says that `s` and `t` have the same
difference along every edge; summing along a walk from `x` to `y` gives the same difference at
the endpoints. Conversely, if `y` is not reachable from `x`, let `s` be `1` on the vertices
reachable from `x` and `0` elsewhere, and `t = 0`: both are constant along edges, but
`s x - s y = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  constructor
  · intro hreach s t hst
    have hedge : ∀ ⦃u v⦄, G.Adj u v → s v - s u = t v - t u := by
      intro u v huv
      have h := hst huv
      rw [one_div, one_div] at h
      have h1 := inv_inj.mp h
      have h2 : Real.exp (s v - s u) = Real.exp (t v - t u) := add_left_cancel h1
      exact Real.exp_injective h2
    obtain ⟨p⟩ := hreach
    have key : ∀ {a b : V} (p : G.Walk a b), s a - s b = t a - t b := by
      intro a b p
      induction p with
      | nil => rw [sub_self, sub_self]
      | cons h _ ih => linarith [hedge h]
    exact key p
  · intro h
    by_contra hnr
    classical
    have h1 := h (fun v => if G.Reachable x v then (1 : ℝ) else 0) (fun _ => 0) (by
      intro u v huv
      have hiff : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun hu => hu.trans huv.reachable, fun hv => hv.trans huv.symm.reachable⟩
      have heq : (if G.Reachable x v then (1 : ℝ) else 0) =
          (if G.Reachable x u then (1 : ℝ) else 0) := if_congr hiff.symm rfl rfl
      show 1 / (1 + Real.exp ((if G.Reachable x v then (1 : ℝ) else 0) -
        (if G.Reachable x u then (1 : ℝ) else 0))) = 1 / (1 + Real.exp ((0 : ℝ) - 0))
      rw [heq, sub_self, sub_self])
    have h2 : (if G.Reachable x x then (1 : ℝ) else 0) -
        (if G.Reachable x y then (1 : ℝ) else 0) = (0 : ℝ) - 0 := h1
    rw [if_pos (SimpleGraph.Reachable.refl x), if_neg hnr] at h2
    norm_num at h2
