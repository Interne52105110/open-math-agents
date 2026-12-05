import OMAStatements.S_mo_236384
import Mathlib

/-!
The statement is false. Take A = ℂ × ℂ with s (x, y) = (conj y, conj x): an involutive, additive,
antimultiplicative, conjugate-linear isometry. The element a = (I, -I) is fixed by s, but
r - a = (r - I, r + I) is a unit for every real r, so the real spectrum of a is empty. Then
C(spectrum ℝ a, ℂ) has 1 = 0, and any algebra hom φ would give 1 = φ 1 = φ 0 = 0 in ℂ × ℂ.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro h
  let s : ℂ × ℂ → ℂ × ℂ := fun x => (star x.2, star x.1)
  have hx : ∀ r : ℝ, IsUnit (((r : ℂ), (r : ℂ)) - (Complex.I, -Complex.I)) := by
    intro r
    rw [Prod.isUnit_iff]
    refine ⟨isUnit_iff_ne_zero.2 ?_, isUnit_iff_ne_zero.2 ?_⟩
    · intro h0
      have := congrArg Complex.im h0
      simp at this
    · intro h0
      have := congrArg Complex.im h0
      simp at this
  obtain ⟨φ, -, -⟩ := h (ℂ × ℂ) s (by intro x; simp [s]) (by intro x y; simp [s])
    (by intro x y; simp [s, mul_comm]) (by intro c x; simp [s])
    (by intro x; simp [s, max_comm, Prod.norm_def x])
    (Complex.I, -Complex.I) (by simp [s])
  apply one_ne_zero (α := ℂ × ℂ)
  rw [← map_one φ, ← map_zero φ]
  congr 1
  ext x
  exfalso
  have hm := x.2
  rw [spectrum.mem_iff] at hm
  exact hm (hx _)
