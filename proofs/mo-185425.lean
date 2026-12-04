import OMAStatements.S_mo_185425
import Mathlib

/-!
Given the walks `X a` from `x` and `Y a` from `y` to the points `a` of `T`, pick `a` in the
finite nonempty set `T` minimising `length (X a) + length (Y a)` and route through it: follow
`X a`, then `Y a` backwards. When all the walks are shortest, the length of the route is the
minimum over `a` of `dist x a + dist y a`, hence at most each of these sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_185425.main := by
  intro V _ G T hT
  have hne : Nonempty T := hT.to_subtype
  have hmin : ∀ (x y : V) (X : (a : T) → G.Walk x a.val) (Y : (a : T) → G.Walk y a.val),
      ∃ a : T, ∀ b : T, (X a).length + (Y a).length ≤ (X b).length + (Y b).length := by
    intro x y X Y
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : T => (X a).length + (Y a).length) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose m hm using hmin
  refine ⟨fun x y X Y => (X (m x y X Y)).append (Y (m x y X Y)).reverse, ?_⟩
  intro x y X Y hX hY a
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, ← hX a, ← hY a]
  exact hm x y X Y a
