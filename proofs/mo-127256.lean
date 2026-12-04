import OMAStatements.S_mo_127256
import Mathlib

/-!
Membership in the translated cone is membership of `(x - c, t - A c)` in the cone. The covector
`(-s i, 1)` is the unique one with last coordinate `1` (evaluate at `t = 0`). The lower height is
the maximum of the finitely many values `s i (x - c)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_127256.main := by
  intro V _ _ σ _ _ s A c K Kc
  have h1 : ∀ x t, (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c := by
    intro x t
    show (∃ p, p ∈ K ∧ (c + p.1, A c + p.2) = (x, t)) ↔ _
    constructor
    · rintro ⟨⟨y, r⟩, hy, heq⟩ i
      have hy' : ∀ i, s i y ≤ r := hy
      rw [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [add_sub_cancel_left, add_sub_cancel_left]
      exact hy' i
    · intro h
      exact ⟨(x - c, t - A c), h, Prod.ext (add_sub_cancel c x) (add_sub_cancel (A c) t)⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(-s i, 1), ⟨rfl, fun x t => ?_⟩, ?_⟩
    · change (-s i) x + 1 * t = t - s i x
      rw [LinearMap.neg_apply]
      ring
    · rintro ⟨f, b⟩ ⟨hb, hf⟩
      change b = 1 at hb
      subst hb
      refine Prod.ext ?_ rfl
      apply LinearMap.ext
      intro x
      have hx := hf x 0
      change f x + 1 * 0 = 0 - s i x at hx
      change f x = (-s i) x
      rw [LinearMap.neg_apply]
      linarith
  · intro i
    refine ⟨rfl, fun x t => ?_⟩
    rw [LinearMap.neg_apply]
    constructor <;> intro h <;> linarith
  · intro x
    obtain ⟨i₀, hmax⟩ : ∃ i₀, ∀ i, s i (x - c) ≤ s i₀ (x - c) :=
      Finite.exists_max (fun i => s i (x - c))
    refine ⟨s i₀ (x - c), ⟨⟨i₀, rfl⟩, ?_⟩, fun t => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hmax i
    · rw [h1]
      constructor
      · intro h
        linarith [h i₀]
      · intro h i
        linarith [hmax i]
