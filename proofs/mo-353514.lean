import OMAStatements.S_mo_353514
import Mathlib

/-!
Every term has size at least two. This leaves only three closed terms
of size at most seven. The sole reduction of omega reproduces omega.
-/

open OMA.S_mo_353514 in
theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  have lo (t : Term) : 2 ≤ size t := by
    cases t <;> simp only [size] <;> omega
  have cl (t : Term) (h : ClosedAt 0 t) : 4 ≤ size t := by
    cases t with
    | var n => simp [ClosedAt] at h
    | lam t => rw [size]; have := lo t; omega
    | app t u => rw [size]; have := lo t; omega
  have small (t : Term) (h : ClosedAt 0 t) (b : size t ≤ 7) :
      t = .lam (.var 0) ∨ t = .lam (.lam (.var 0)) ∨ t = .lam (.lam (.var 1)) := by
    cases t with
    | var n => simp [ClosedAt] at h
    | app t u =>
      rw [ClosedAt] at h
      rw [size] at b
      have ht := cl t h.1
      have := lo u
      omega
    | lam t =>
      rw [ClosedAt] at h
      rw [size] at b
      cases t with
      | var n =>
        rw [ClosedAt] at h
        have : n = 0 := by omega
        exact Or.inl (by rw [this])
      | app t u =>
        rw [size] at b
        have ht := lo t
        have hu := lo u
        omega
      | lam t =>
        rw [ClosedAt] at h
        rw [size] at b
        cases t with
        | var n =>
          rw [ClosedAt] at h
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        | lam t => rw [size] at b; have := lo t; omega
        | app t u => rw [size] at b; have := lo t; omega
  have nv (n : ℕ) : IsNormal (.var n) := by
    intro u s
    cases s
  have nl {t : Term} (h : IsNormal t) : IsNormal (.lam t) := by
    intro u s
    cases s with
    | lam s => exact h _ s
  have nd : IsNormal (.lam (.app (.var 0) (.var 0))) := by
    apply nl
    intro u s
    cases s with
    | appL s => cases s
    | appR s => cases s
  have loop (u : Term) (h : Relation.ReflTransGen Step omegaTerm u) : u = omegaTerm := by
    induction h with
    | refl => rfl
    | tail _ s ih =>
      rw [ih] at s
      unfold omegaTerm at s
      cases s with
      | beta => rfl
      | appL s => exact (nd _ s).elim
      | appR s => exact (nd _ s).elim
  refine ⟨?_, ?_, nl (nv 0), ?_, nl (nl (nv 0)), ?_, nl (nl (nv 1)),
    by simp [omegaTerm, ClosedAt], rfl, loop, ?_⟩
  · intro t h
    by_cases b : size t ≤ 7
    · rcases small t h b with rfl | rfl | rfl <;> decide
    · omega
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      simp [ClosedAt, size]
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      simp [ClosedAt, size]
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp [size] at *
    · rintro rfl
      simp [ClosedAt, size]
  · rintro ⟨u, h, hu⟩
    rw [loop u h] at hu
    exact hu _ (Step.beta _ _)
