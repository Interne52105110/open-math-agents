import OMAStatements.S_mo_238152
import Mathlib

/-!
Part 1 is an instance. Part 2: the lift is read off the singleton finsets, and compatibility
gives the other values. Part 3: each finite-dimensional rational space is countable, so a
countable product of them injects into `ℕ → ℚ`; composing with the injection of `Set (ℕ → ℚ)`
into `(ℕ → ℚ) → ℚ` given by indicator functions would contradict Cantor's theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238152.main := by
  refine ⟨fun s => inferInstance, ?_, ?_⟩
  · intro x hx
    refine ⟨fun v => x {v} ⟨v, Finset.mem_singleton_self v⟩, ?_, ?_⟩
    · intro s i
      exact (hx {i.1} s (Finset.singleton_subset_iff.mpr i.2) ⟨i.1, Finset.mem_singleton_self _⟩).symm
    · intro y' hy'
      funext v
      exact hy' {v} ⟨v, Finset.mem_singleton_self v⟩
  · intro V _ _ _ ⟨e, he⟩
    classical
    have hcount : ∀ n, Countable (V n) := fun n =>
      (Module.finBasis ℚ (V n)).equivFun.toEquiv.injective.countable
    choose c hc using fun n => exists_injective_nat (V n)
    let Ψ : ((n : ℕ) → V n) → (ℕ → ℚ) := fun v n => ((c n (v n) : ℕ) : ℚ)
    have hΨ : Function.Injective Ψ := by
      intro a b h
      funext n
      exact hc n (Nat.cast_injective (congrFun h n))
    let ι : Set (ℕ → ℚ) → ((ℕ → ℚ) → ℚ) := fun S t => if t ∈ S then 1 else 0
    have hι : Function.Injective ι := by
      intro S S' h
      ext t
      have ht := congrFun h t
      by_cases h1 : t ∈ S <;> by_cases h2 : t ∈ S' <;> simp [ι, h1, h2] at ht ⊢
    exact Function.cantor_injective (fun S => Ψ (e (ι S))) (hΨ.comp (he.comp hι))
