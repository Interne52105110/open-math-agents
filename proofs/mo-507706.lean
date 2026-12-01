import OMAStatements.S_mo_507706

/-!
In a field of characteristic `3`, `t ^ 3 - t = t (t - 1) (t - 2)`, so the solutions of
`x v ^ 3 - x v = 0` are `0, 1, 2`, and these three elements are distinct.

* Given `x`, colour `v` by the element of `Fin 3` whose image is `x v`. If two adjacent vertices
  had the same colour, then `x u = x v` and the edge equation would read `(-1) * (-2) = 0`,
  i.e. `2 = 0`, which is false.
* Given a colouring `c`, let `x v` be the image of `c v` in `K`. The cube equation holds for
  `0, 1, 2`, and for `a ≠ b` in `{0, 1, 2}` the product `(a - b - 1) (a - b - 2)` is `0`, `6` or
  `12`, hence zero in `K`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero h1
  constructor
  · rintro ⟨x, hadj, hx⟩
    have hval : ∀ v, ∃ i : Fin 3, x v = ((i : ℕ) : K) := by
      intro v
      have h : x v * ((x v - 1) * (x v - 2)) = 0 := by
        linear_combination hx v + (-(x v) ^ 2 + x v) * h3
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simp [h]⟩
      · rcases mul_eq_zero.mp h with h | h
        · exact ⟨1, by simp [sub_eq_zero.mp h]⟩
        · exact ⟨2, by simp [sub_eq_zero.mp h]⟩
    choose col hcol using hval
    show Nonempty (G.Coloring (Fin 3))
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv hc
    have hxuv : x u = x v := by rw [hcol u, hcol v, hc]
    have h := hadj u v huv
    rw [hxuv] at h
    exact h2 (by linear_combination h)
  · rintro ⟨c⟩
    have key : ∀ a b : ℕ, a < 3 → b < 3 → a ≠ b →
        ((a : K) - (b : K) - 1) * ((a : K) - (b : K) - 2) = 0 := by
      intro a b ha hb hab
      interval_cases a <;> interval_cases b <;> first
        | exact absurd rfl hab
        | (push_cast; linear_combination (0 : K) * h3)
        | (push_cast; linear_combination (2 : K) * h3)
        | (push_cast; linear_combination (4 : K) * h3)
    have key2 : ∀ a : ℕ, a < 3 → (a : K) ^ 3 - (a : K) = 0 := by
      intro a ha
      interval_cases a <;> first
        | (push_cast; linear_combination (0 : K) * h3)
        | (push_cast; linear_combination (2 : K) * h3)
    refine ⟨fun v => (((c v : Fin 3) : ℕ) : K), fun u v huv => ?_, fun v => ?_⟩
    · exact key _ _ (c u).isLt (c v).isLt fun h => c.valid huv (Fin.ext h)
    · exact key2 _ (c v).isLt
