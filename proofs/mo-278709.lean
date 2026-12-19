import OMAStatements.S_mo_278709
import Mathlib

/-!
Iterating I ≤ (e) + I*I gives I ≤ (e) + I^(k+1) for every k; nilpotency gives I = (e).
Injectivity: a kernel element is a*e with fst (φ a) = 0, so a = b*e and the element is b*e*e = 0.
Surjectivity: correct the second coordinate by adding x'*e.
-/

open TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e hnil hI hsurj hee hφe hle
  obtain ⟨n, hn⟩ := hnil
  have he : e ∈ I := (hI e).2 (by rw [hφe, DualNumber.fst_eps])
  have key : ∀ k : ℕ, I ≤ Ideal.span {e} ⊔ I ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      exact le_sup_right
    | succ k ih =>
      calc I ≤ Ideal.span {e} ⊔ I * I := hle
        _ ≤ Ideal.span {e} ⊔ I * (Ideal.span {e} ⊔ I ^ (k + 1)) :=
          sup_le_sup_left (Ideal.mul_mono_right ih) _
        _ = Ideal.span {e} ⊔ (I * Ideal.span {e} ⊔ I ^ (k + 1 + 1)) := by
          rw [Ideal.mul_sup, pow_succ' I (k + 1)]
        _ ≤ Ideal.span {e} ⊔ I ^ (k + 1 + 1) :=
          sup_le le_sup_left (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)
  have hIJ : I = Ideal.span {e} := by
    apply le_antisymm
    · have h := key n
      rw [pow_succ, hn, Ideal.bot_mul, sup_bot_eq] at h
      exact h
    · exact Ideal.span_le.2 (Set.singleton_subset_iff.2 he)
  refine ⟨hIJ, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have xI : x ∈ I := (hI x).2 (by rw [hx, fst_zero])
    rw [hIJ, Ideal.mem_span_singleton'] at xI
    obtain ⟨a, rfl⟩ := xI
    rw [map_mul, hφe] at hx
    have h2 := congrArg snd hx
    rw [DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps] at h2
    have aI : a ∈ I := (hI a).2 (by simpa using h2)
    rw [hIJ, Ideal.mem_span_singleton'] at aI
    obtain ⟨b, rfl⟩ := aI
    rw [mul_assoc, hee, mul_zero]
  · intro y
    obtain ⟨x, hx⟩ := hsurj (fst y)
    obtain ⟨x', hx'⟩ := hsurj (snd y - snd (φ x))
    refine ⟨x + x' * e, ?_⟩
    ext
    · rw [map_add, map_mul, hφe, fst_add, fst_mul, DualNumber.fst_eps, mul_zero, add_zero, hx]
    · rw [map_add, map_mul, hφe, snd_add, DualNumber.snd_mul, DualNumber.snd_eps,
        DualNumber.fst_eps, mul_one, mul_zero, add_zero, hx']
      ring
