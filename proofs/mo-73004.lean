import OMAStatements.S_mo_73004
import Mathlib

/-!
First part: `f = 0` and `g =` the indicator of the all-true sequence are invariant under every
permutation of the coordinates; `f` cannot separate the all-false and all-true sequences while
`g` does. Second part: an injective function is invariant under the identity, and a set of
representatives for an injective function must contain every sequence, so it has `2 ^ n` elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  constructor
  · intro n hn perms
    refine ⟨fun _ => 0, fun s => if ∀ i, s i = true then 1 else 0, ?_, ?_,
      fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p _ s
      rfl
    · intro p _ s
      have h : (∀ i, (s ∘ p) i = true) ↔ ∀ i, s i = true := by
        constructor
        · intro h i
          have h1 := h (p.symm i)
          rwa [Function.comp_apply, Equiv.apply_symm_apply] at h1
        · intro h i
          exact h (p i)
      exact if_congr h rfl rfl
    · have hF : ¬ ∀ i : Fin n, (fun _ : Fin n => false) i = true :=
        fun h => Bool.false_ne_true (h ⟨0, by omega⟩)
      have hT : ∀ i : Fin n, (fun _ : Fin n => true) i = true := fun _ => rfl
      show (if ∀ i : Fin n, (fun _ : Fin n => false) i = true then (1 : ℝ) else 0) ≠
        if ∀ i : Fin n, (fun _ : Fin n => true) i = true then (1 : ℝ) else 0
      rw [if_neg hF, if_pos hT]
      exact zero_ne_one
  · intro n
    have hinj : Function.Injective
        fun s : Fin n → Bool => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ) :=
      fun a b hab => (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective hab))
    refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), ?_, ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · intro reps h
      have hall : reps = Finset.univ := by
        refine Finset.eq_univ_of_forall fun s => ?_
        obtain ⟨t, ht, hts⟩ := h s
        have hts' : t = s := hinj hts
        rwa [hts'] at ht
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
