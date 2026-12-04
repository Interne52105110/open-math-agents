import OMAStatements.S_mo_414330
import Mathlib

/-!
Take `S n a = cup (n - x) a a + cup (n - x + 1) a (d a)`, as the statement prescribes.
Degrees: both terms lie in `G (n + x)`. If `d a = 0` the second term is `cup _ a 0 = 0`.
Finally `d (S n a)` expands by the boundary formula into
`A + B + E + E + (D + 0 + B + A)` with `D = cup (n - x + 1) (d a) (d a)`, and all terms other
than `D` cancel in pairs because `c + c = 0`; `S (n + 1) (d a) = D + cup _ (d a) 0 = D`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414330.main := by
  intro C _ h2 G d hdd hG cup hc0 hcG hdc x
  refine ⟨fun n a => cup (n - x) a a + cup (n - x + 1) a (d a), fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro n a ha
    have h1 := hcG (n - x) n n a a ha ha
    have h3 := hcG (n - x + 1) n (n + 1) a (d a) ha (hG n a ha)
    have e1 : n + n - (n - (x : ℤ)) = n + x := by ring
    have e2 : n + (n + 1) - (n - (x : ℤ) + 1) = n + x := by ring
    rw [e1] at h1
    rw [e2] at h3
    exact (G (n + x)).add_mem h1 h3
  · intro n a ha
    show cup (n - x) a a + cup (n - x + 1) a (d a) = cup (n - x) a a
    rw [ha, hc0, add_zero]
  · intro n a
    show d (cup (n - x) a a + cup (n - x + 1) a (d a)) =
      cup (n + 1 - x) (d a) (d a) + cup (n + 1 - x + 1) (d a) (d (d a))
    have e3 : n + 1 - (x : ℤ) = n - x + 1 := by ring
    have e4 : n - (x : ℤ) + 1 - 1 = n - x := by ring
    have key : ∀ A B E D : C,
        A + B + E + E + (D + 0 + B + A) = D + 0 + (A + A + (B + B) + (E + E)) := by
      intro A B E D
      abel
    rw [map_add, hdc, hdc, hdd, hc0, hc0, e3, e4, key, h2 (cup (n - x) (d a) a),
      h2 (cup (n - x) a (d a)), h2 (cup (n - x - 1) a a)]
    abel
