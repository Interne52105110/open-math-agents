import OMAStatements.S_mo_250313
import Mathlib

/-!
The statement is false. The Drinfeld polynomials only see the segments of length at most `n - 1`,
so two multisegments made of one segment of full length `n` with different units have the same
Drinfeld polynomials (all equal to `1`). For `n = m = 2` take the segments `(2, 1)` and `(2, -1)`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250313.main) := by
  intro h
  have key : ∀ (u : ℂˣ) (i : Fin (2 - 1)),
      OMA.S_mo_250313.drinfeld 2 {((2 : ℕ), u)} i = 1 := by
    intro u i
    simp [OMA.S_mo_250313.drinfeld, Multiset.filter_singleton]
  have adm : ∀ u : ℂˣ, OMA.S_mo_250313.admissible 2 2 {((2 : ℕ), u)} := by
    intro u
    refine ⟨fun t ht => ?_, by simp⟩
    rw [Multiset.mem_singleton] at ht
    subst ht
    exact ⟨by norm_num, le_refl _⟩
  have h1 := h 2 (le_refl 2) 2 {((2 : ℕ), (1 : ℂˣ))} {((2 : ℕ), (-1 : ℂˣ))} (adm 1) (adm (-1))
    (funext fun i => (key 1 i).trans (key (-1) i).symm)
  rw [Multiset.singleton_inj, Prod.mk.injEq] at h1
  have h2 := congrArg Units.val h1.2
  norm_num at h2
