import OMAStatements.S_mo_233605
import Mathlib

/-!
A derivation sends `I ^ (j + 1)` into `I ^ j` (Leibniz rule and induction on `j`), so a composite of
`k` derivations sends `I ^ (k + 1)` into `I`, the kernel of the evaluation. Hence `e ∘ iter xs`
vanishes on `van e k` and factors through the quotient (`Submodule.liftQ`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_233605.main := by
  intro A _ _ P e xs
  have h1 : ∀ (I : Ideal A) (X : Derivation ℂ A A) (j : ℕ), ∀ a ∈ I ^ (j + 1), X a ∈ I ^ j := by
    intro I X j
    induction j with
    | zero =>
      intro a _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ j ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on (C := fun a => X a ∈ I ^ (j + 1)) ha ?_ ?_
      · intro m hm n hn
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hm) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hn (ih m hm)
      · intro x y hx hy
        rw [map_add]
        exact Ideal.add_mem _ hx hy
  have h2 : ∀ (I : Ideal A) (ys : List (Derivation ℂ A A)) (j : ℕ) (f : A),
      f ∈ I ^ (ys.length + j) → OMA.S_mo_233605.iter ys f ∈ I ^ j := by
    intro I ys
    induction ys with
    | nil =>
      intro j f hf
      show f ∈ _
      simpa using hf
    | cons X ys ih =>
      intro j f hf
      show OMA.S_mo_233605.iter ys (X f) ∈ I ^ j
      have hl : (X :: ys).length + j = ys.length + j + 1 := by simp; omega
      rw [hl] at hf
      exact ih j (X f) (h1 I X _ f hf)
  have hker : ∀ p : P, OMA.S_mo_233605.van (e p) xs.length ≤
      LinearMap.ker (((e p).toLinearMap).comp (OMA.S_mo_233605.iter xs)) := by
    intro p f hf
    have hf' : f ∈ (RingHom.ker (e p).toRingHom) ^ (xs.length + 1) := hf
    have := h2 _ xs 1 f hf'
    rw [pow_one, RingHom.mem_ker] at this
    exact this
  exact ⟨fun p => (OMA.S_mo_233605.van (e p) xs.length).liftQ
    (((e p).toLinearMap).comp (OMA.S_mo_233605.iter xs)) (hker p), fun _ _ => rfl⟩
