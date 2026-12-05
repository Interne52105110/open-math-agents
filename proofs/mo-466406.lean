import OMAStatements.S_mo_466406
import Mathlib

/-!
Take the metric d x y = 0 if x = y, 1 if x, y are adjacent, 2 otherwise, and v = u.
An isometry preserves distance 1, hence adjacency, so it is a graph automorphism and is the
identity by rigidity. If d i k ≠ d j l, either exactly one of the pairs is diagonal (row or
column orthogonality) or adjacency differs (the hypothesis Preserves u G.Adj).
-/

theorem OMA.solution : type_of% @OMA.S_mo_466406.main := by
  intro X A _ _ G rigid u hu hnc hP
  classical
  let d : X → X → ℝ := fun x y => if x = y then 0 else if G.Adj x y then 1 else 2
  have d0 : ∀ x y, 0 ≤ d x y := by
    intro x y
    simp only [d]
    split_ifs <;> norm_num
  have d2 : ∀ x y, d x y ≤ 2 := by
    intro x y
    simp only [d]
    split_ifs <;> norm_num
  have d1 : ∀ x y, x ≠ y → 1 ≤ d x y := by
    intro x y h
    simp only [d, h, ↓reduceIte]
    split_ifs <;> norm_num
  have dself : ∀ x, d x x = 0 := by
    intro x
    simp [d]
  have dcomm : ∀ x y, d x y = d y x := by
    intro x y
    by_cases h : x = y
    · subst h
      rfl
    · simp only [d, h, Ne.symm h, G.adj_comm, ↓reduceIte]
  have dtri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    by_cases hxz : x = z
    · subst hxz
      rw [dself]
      linarith [d0 x y, d0 y x]
    by_cases hxy : x = y
    · subst hxy
      rw [dself]
      linarith
    by_cases hyz : y = z
    · subst hyz
      rw [dself]
      linarith
    linarith [d2 x z, d1 x y hxy, d1 y z hyz]
  have deq : ∀ x y, d x y = 0 → x = y := by
    intro x y h
    by_contra hne
    linarith [d1 x y hne]
  have hadj : ∀ a b, G.Adj a b ↔ d a b = 1 := by
    intro a b
    by_cases h : a = b
    · subst h
      simp [d]
    · simp only [d, h, ↓reduceIte]
      split_ifs <;> norm_num [*]
  let m : MetricSpace X :=
    { dist := d
      dist_self := dself
      dist_comm := dcomm
      dist_triangle := dtri
      eq_of_dist_eq_zero := fun h => deq _ _ h }
  refine ⟨m, ?_, u, hu, hnc, ?_⟩
  · intro f x
    let iso : G ≃g G :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          have e : d (f.toEquiv a) (f.toEquiv b) = d a b := f.dist_eq a b
          rw [hadj, hadj, e] }
    exact rigid iso x
  · intro i j k l h
    change d i k ≠ d j l at h
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := by
        intro hjl
        subst hjl
        exact h (by rw [dself, dself])
      exact hu.rowOrth i j l hjl
    by_cases hjl : j = l
    · subst hjl
      exact hu.colOrth i k j hik
    apply hP i j k l
    intro hA
    apply h
    simp only [d, hik, hjl, hA, ↓reduceIte]
