import OMAStatements.S_mo_419368
import Mathlib

/-!
Use the family `f d A x = ±(1 + c d A)` with sign `+` exactly on `A`, where `c d A ≥ 0` is
injective in `A`. It shatters the whole domain at margin `1`, and any single value `±(1 + c d A)`
determines `c d A`, hence `A`, hence the whole function: the decoder reads `A` from `|v| - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  intro d
  have hc0 : ∀ A, 0 ≤ OMA.S_mo_419368.c d A := by
    intro A
    unfold OMA.S_mo_419368.c
    positivity
  have hcinj : Function.Injective (OMA.S_mo_419368.c d) := by
    intro A B h
    unfold OMA.S_mo_419368.c at h
    have hpos : (0 : ℝ) < (Fintype.card (Finset (Fin d)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_left_inj' hpos.ne'] at h
    exact (Fintype.equivFin _).injective (Fin.ext (by exact_mod_cast h))
  have habs : ∀ A x, |OMA.S_mo_419368.f d A x| = 1 + OMA.S_mo_419368.c d A := by
    intro A x
    have h1 := hc0 A
    unfold OMA.S_mo_419368.f
    by_cases hx : x ∈ A
    · rw [if_pos hx, one_mul, abs_of_nonneg (by linarith)]
    · rw [if_neg hx, neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
  classical
  refine ⟨Set.range (OMA.S_mo_419368.f d),
    fun p => if h : ∃ A, |p.2| = 1 + OMA.S_mo_419368.c d A then
      OMA.S_mo_419368.f d h.choose else 0, ?_, ?_⟩
  · intro A _
    have h1 := hc0 A
    refine ⟨OMA.S_mo_419368.f d A, ⟨A, rfl⟩, fun x _ => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · unfold OMA.S_mo_419368.f
      rw [if_pos hx, one_mul]
      linarith
    · unfold OMA.S_mo_419368.f
      rw [if_neg hx, neg_one_mul]
      linarith
  · rintro _ ⟨A, rfl⟩ x
    have hex : ∃ B, |OMA.S_mo_419368.f d A x| = 1 + OMA.S_mo_419368.c d B := ⟨A, habs A x⟩
    show (if h : ∃ B, |OMA.S_mo_419368.f d A x| = 1 + OMA.S_mo_419368.c d B then
      OMA.S_mo_419368.f d h.choose else 0) = OMA.S_mo_419368.f d A
    rw [dif_pos hex]
    have h2 := hex.choose_spec
    have h4 := habs A x
    have h3 : OMA.S_mo_419368.c d A = OMA.S_mo_419368.c d hex.choose := by linarith
    rw [← hcinj h3]
