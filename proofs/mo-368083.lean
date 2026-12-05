import OMAStatements.S_mo_368083
import Mathlib

/-!
The statement is false. The points `(4, 1)` and `(5, 1)` are both interior, and neither is a sum
of two interior points, because interior points have second coordinate at least `1`. For
`m = (a, 1)` with `a ≥ 4`, a dual point `u` with `u.1 * a + u.2 = 1` has `u.1 ≥ 0` and
`0 ≤ 2 * u.1 + u.2 = 1 - (a - 2) * u.1`, which forces `u.1 = 0` and `u.2 = 1`. So both sets `S m`
equal `{(0, 1)}`: they are nonempty and equal, while the two points differ.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368083.main) := by
  intro h
  have hmin : ∀ a : ℤ, 3 ≤ a → OMA.S_mo_368083.InteriorMinimal (a, 1) := by
    intro a ha
    unfold OMA.S_mo_368083.InteriorMinimal OMA.S_mo_368083.Interior
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (0 : ℤ) < 1
      norm_num
    · show 2 * (1 : ℤ) < a
      omega
    · rintro ⟨p, q, hp, hq, e⟩
      have e2 : (1 : ℤ) = p.2 + q.2 := congrArg Prod.snd e
      have h1 : 0 < p.2 := hp.1
      have h2 : 0 < q.2 := hq.1
      omega
  have hS4 : OMA.S_mo_368083.S (4, 1) = {((0 : ℤ), (1 : ℤ))} := by
    ext ⟨u1, u2⟩
    simp only [OMA.S_mo_368083.S, OMA.S_mo_368083.Dual, OMA.S_mo_368083.Dot, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  have hS5 : OMA.S_mo_368083.S (5, 1) = {((0 : ℤ), (1 : ℤ))} := by
    ext ⟨u1, u2⟩
    simp only [OMA.S_mo_368083.S, OMA.S_mo_368083.Dual, OMA.S_mo_368083.Dot, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  have h45 := h (4, 1) (5, 1) (hmin 4 (by norm_num)) (hmin 5 (by norm_num))
    ⟨(0, 1), by rw [hS4]; rfl⟩ (hS4.trans hS5.symm)
  have h3 : (4 : ℤ) = 5 := congrArg Prod.fst h45
  omega
