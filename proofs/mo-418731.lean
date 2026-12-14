import OMAStatements.S_mo_418731
import Mathlib

/-!
An infinite subset of the naturals supplies a sequence above the identity. Conversely a finite set bounds every germ eventually in it.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hu
  have hc : (U : Filter ℕ) ≤ cofinite := by
    rcases U.le_cofinite_or_eq_pure with h | ⟨a, rfl⟩
    · exact h
    · exact (hu a (by simp)).elim
  have aux (P : ℕ → Prop) : Set.Infinite {n | P n} ↔
      ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧
        x.LiftPred P := by
    constructor
    · intro hi
      have ex : ∀ n : ℕ, ∃ m, P m ∧ n < m := fun n => hi.exists_gt n
      choose f hf hgt using ex
      refine ⟨↑f, ?_, Germ.liftPred_coe.mpr (Eventually.of_forall hf)⟩
      intro k
      have he : ∀ᶠ n in (U : Filter ℕ), k < f n :=
        ((eventually_gt_atTop k).filter_mono (hc.trans Nat.cofinite_eq_atTop.le)).mono
          fun n hn => hn.trans (hgt n)
      apply lt_of_le_not_ge
      · exact he.mono fun _ hn => hn.le
      · intro h
        have h' : ∀ᶠ n in (U : Filter ℕ), f n ≤ k := h
        obtain ⟨_, h1, h2⟩ := (he.and h').exists
        exact h1.not_ge h2
    · rintro ⟨x, hx, hp⟩ fin
      obtain ⟨k, hk⟩ := fin.bddAbove
      apply (hx k).not_ge
      clear hx
      revert hp
      induction x using Germ.inductionOn with
      | _ f => exact fun h => (Germ.liftPred_coe.mp h).mono fun _ hn => hk hn
  exact ⟨aux _, aux _⟩