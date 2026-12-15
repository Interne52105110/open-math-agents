import OMAStatements.S_mo_356391
import Mathlib

/-!
Each sum has at most one contributing index. Its binomial divides a
factorial below the prime. Use two independent flips on four points.
-/

open OMA.S_mo_356391 in
theorem OMA.solution : type_of% @OMA.S_mo_356391.main := by
  have cb (n k : ℕ) : binom n k = n.choose k := by
    induction n generalizing k with
    | zero => cases k <;> rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]
  have sm (n : ℕ) (f : ℕ → ℤ) : natSumInt n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [natSumInt]
    | succ n ih => rw [natSumInt, ih, Finset.sum_range_succ]
  have nd (p n k : ℕ) (hp : IsPrime p) (hn : n < p) (hk : k ≤ n) :
      ¬ (p : ℤ) ∣ (binom n k : ℤ) := by
    rw [cb, Int.natCast_dvd_natCast]
    intro h
    apply hn.not_ge
    apply (Nat.prime_def.mpr hp).dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp h
    have := hp.1
    unfold hasseGaussian
    dsimp only
    rw [sm]
    constructor
    · intro he
      rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega : (p-1)/2 + 2*i ≠ p-1))]
      exact Int.zero_emod _
    · intro he
      rw [Finset.sum_eq_single_of_mem ((p-1)/4) (Finset.mem_range.mpr (by omega))
        (fun i _ hi => if_neg (by omega)), if_pos (by omega), ne_eq, ← Int.dvd_iff_emod_eq_zero]
      have hh := nd p ((p-1)/2) ((p-1)/4) hp (by omega) (by omega)
      unfold signPow
      split <;> simpa using hh
  · intro p hp h
    unfold hasseEisenstein
    dsimp only
    rw [sm]
    constructor
    · intro he
      rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega : 3*i ≠ p-1))]
      exact Int.zero_emod _
    · intro he
      rw [Finset.sum_eq_single_of_mem ((p-1)/3) (Finset.mem_range.mpr (by omega))
        (fun i _ hi => if_neg (by omega)), if_pos (by omega), ne_eq, ← Int.dvd_iff_emod_eq_zero]
      exact nd _ _ _ hp (by omega) (by omega)
  · rintro d D Φ ht ⟨x,k,hk⟩ ho
    have eq (n : ℕ) : Φ (iterFrob D n x) = Φ x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterFrob, ho, ih]
    specialize eq k
    rw [hk, ht] at eq
    cases e : Φ x <;> simp [e] at eq
  · intro d D Φ h x
    rw [h]
  · let D : CMFrobData 2 :=
      ⟨![2,3,0,1], ![1,0,3,2], by decide, by decide, by decide⟩
    let P : Fin 4 → Bool := ![false,false,true,true]
    have ho : ∀ x, P (D.frob x) = P x := by unfold P D; decide
    have ht : ∀ x, P (D.conj x) = !P x := by unfold P D; decide
    refine ⟨D, ?_, ?_, ⟨P, ht, ho⟩, ![false,true,true,false], ?_, ?_⟩
    · intro x k h
      have eq (n : ℕ) : P (iterFrob D n x) = P x := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterFrob, ho, ih]
      specialize eq k
      rw [h, ht] at eq
      cases e : P x <;> simp [e] at eq
    · unfold D
      decide
    · unfold IsCMType D
      decide
    · intro h
      exact Bool.noConfusion (h 0)
