import OMAStatements.S_mo_362799
import Mathlib

/-!
The generators are the indicator functions `Pi.single p 1`: every `Pi.single p n` is a sum of `n` of them
and every function is the sum of its single components. The pointwise order on `P → ℕ` is the
factorization order (take the pointwise difference). The map `p ↦ (q ↦ if q ≤ p then 1 else 0)` is an
order embedding of `P`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => Pi.single p 1, ?_⟩, fun a b => ⟨fun h => ⟨fun p => b p - a p, ?_⟩, ?_⟩, ?_⟩
  · have hs : ∀ (p : P) (n : ℕ), (Pi.single p n : P → ℕ) ∈
        AddSubmonoid.closure (Set.range fun p : P => (Pi.single p 1 : P → ℕ)) := by
      intro p n
      induction n with
      | zero =>
        rw [Pi.single_zero]
        exact AddSubmonoid.zero_mem _
      | succ n ih =>
        rw [Pi.single_add]
        exact AddSubmonoid.add_mem _ ih (AddSubmonoid.subset_closure ⟨p, rfl⟩)
    rw [AddSubmonoid.eq_top_iff']
    intro a
    rw [← Finset.univ_sum_single a]
    exact AddSubmonoid.sum_mem _ fun p _ => hs p (a p)
  · funext p
    have hp : a p ≤ b p := h p
    show b p = a p + (b p - a p)
    omega
  · rintro ⟨c, rfl⟩ p
    exact Nat.le_add_right (a p) (c p)
  · refine ⟨OrderEmbedding.ofMapLEIff (fun p q => if q ≤ p then 1 else 0) ?_⟩
    intro p p'
    constructor
    · intro h
      by_contra hne
      have h1 : (if p ≤ p then (1 : ℕ) else 0) ≤ (if p ≤ p' then (1 : ℕ) else 0) := h p
      rw [if_pos le_rfl, if_neg hne] at h1
      exact absurd h1 (by decide)
    · intro h q
      show (if q ≤ p then (1 : ℕ) else 0) ≤ (if q ≤ p' then (1 : ℕ) else 0)
      by_cases h1 : q ≤ p
      · have e1 : (if q ≤ p then (1 : ℕ) else 0) = 1 := if_pos h1
        have e2 : (if q ≤ p' then (1 : ℕ) else 0) = 1 := if_pos (h1.trans h)
        exact e1.le.trans e2.ge
      · have e1 : (if q ≤ p then (1 : ℕ) else 0) = 0 := if_neg h1
        exact e1.le.trans (Nat.zero_le _)
