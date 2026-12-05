import OMAStatements.S_mo_256996
import Mathlib

/-!
For a lag d let P d k be the prefix sum of the products e i * e (i + d) over i < k.
By induction, scan e d k = (P d k, P d a, P d b) where P d a and P d b are the minimum
and the maximum of P d i over i ≤ k. A window sum in brute is a difference
P d (d1 + m) - P d d1 of two prefix sums, so each side is bounded by the other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℤ,
      ∀ d k, P d k = (Finset.range k).sum (fun i => e i * e (i + d)) := ⟨_, fun _ _ => rfl⟩
  have hscan : ∀ d k, ∃ a ≤ k, ∃ b ≤ k,
      OMA.S_mo_256996.scan e d k = (P d k, P d a, P d b) ∧
        ∀ i ≤ k, P d a ≤ P d i ∧ P d i ≤ P d b := by
    intro d k
    induction k with
    | zero =>
      refine ⟨0, le_rfl, 0, le_rfl, by simp [hP, OMA.S_mo_256996.scan], fun i hi => ?_⟩
      rw [Nat.le_zero.mp hi]
      exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      obtain ⟨a, ha, b, hb, heq, hab⟩ := ih
      have ht : P d k + e k * e (k + d) = P d (k + 1) := by
        rw [hP, hP, Finset.sum_range_succ]
      have hs : OMA.S_mo_256996.scan e d (k + 1) =
          (P d (k + 1), min (P d a) (P d (k + 1)), max (P d b) (P d (k + 1))) := by
        simp only [OMA.S_mo_256996.scan, heq, ht]
      obtain ⟨a', ha', hma, hla⟩ : ∃ a' ≤ k + 1, min (P d a) (P d (k + 1)) = P d a' ∧
          ∀ i ≤ k + 1, P d a' ≤ P d i := by
        rcases le_total (P d a) (P d (k + 1)) with h1 | h1
        · refine ⟨a, by omega, min_eq_left h1, fun i hi => ?_⟩
          rcases Nat.le_succ_iff.mp hi with hi | hi
          · exact (hab i hi).1
          · subst hi
            exact h1
        · refine ⟨k + 1, le_rfl, min_eq_right h1, fun i hi => ?_⟩
          rcases Nat.le_succ_iff.mp hi with hi | hi
          · exact h1.trans (hab i hi).1
          · subst hi
            exact le_rfl
      obtain ⟨b', hb', hmb, hlb⟩ : ∃ b' ≤ k + 1, max (P d b) (P d (k + 1)) = P d b' ∧
          ∀ i ≤ k + 1, P d i ≤ P d b' := by
        rcases le_total (P d b) (P d (k + 1)) with h1 | h1
        · refine ⟨k + 1, le_rfl, max_eq_right h1, fun i hi => ?_⟩
          rcases Nat.le_succ_iff.mp hi with hi | hi
          · exact (hab i hi).2.trans h1
          · subst hi
            exact le_rfl
        · refine ⟨b, by omega, max_eq_left h1, fun i hi => ?_⟩
          rcases Nat.le_succ_iff.mp hi with hi | hi
          · exact (hab i hi).2
          · subst hi
            exact h1
      exact ⟨a', ha', b', hb', by rw [hs, hma, hmb], fun i hi => ⟨hla i hi, hlb i hi⟩⟩
  have hwin : ∀ d1 d2 m, d1 ≤ d2 →
      (Finset.range m).sum (fun i => e (i + d1) * e (i + d2)) =
        P (d2 - d1) (d1 + m) - P (d2 - d1) d1 := by
    intro d1 d2 m h
    rw [hP, hP, Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show d1 + i + (d2 - d1) = i + d2 by omega, Nat.add_comm d1 i]
  unfold OMA.S_mo_256996.brute OMA.S_mo_256996.fast
  apply le_antisymm
  · refine Finset.sup_le fun d2 hd2 => Finset.sup_le fun d1 hd1 => Finset.sup_le fun m hm => ?_
    have hd2' := Finset.mem_range.mp hd2
    have hd1' := Finset.mem_range.mp hd1
    have hm' := Finset.mem_range.mp hm
    apply Finset.le_sup_of_le (b := d2 - d1 - 1) (Finset.mem_range.mpr (by omega))
    dsimp only
    rw [show d2 - d1 - 1 + 1 = d2 - d1 by omega]
    obtain ⟨a, ha, b, hb, heq, hab⟩ := hscan (d2 - d1) (N - (d2 - d1))
    rw [heq, hwin d1 d2 m hd1'.le]
    dsimp only
    have h1 := hab (d1 + m) (by omega)
    have h2 := hab d1 (by omega)
    omega
  · refine Finset.sup_le fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    dsimp only
    obtain ⟨a, ha, b, hb, heq, hab⟩ := hscan (j + 1) (N - (j + 1))
    rw [heq]
    dsimp only
    rcases lt_trichotomy a b with h | h | h
    · apply Finset.le_sup_of_le (b := a + (j + 1)) (Finset.mem_range.mpr (by omega))
      apply Finset.le_sup_of_le (b := a) (Finset.mem_range.mpr (by omega))
      apply Finset.le_sup_of_le (b := b - a) (Finset.mem_range.mpr (by omega))
      rw [hwin a (a + (j + 1)) (b - a) (by omega), show a + (j + 1) - a = j + 1 by omega,
        show a + (b - a) = b by omega]
      omega
    · subst h
      simp
    · apply Finset.le_sup_of_le (b := b + (j + 1)) (Finset.mem_range.mpr (by omega))
      apply Finset.le_sup_of_le (b := b) (Finset.mem_range.mpr (by omega))
      apply Finset.le_sup_of_le (b := a - b) (Finset.mem_range.mpr (by omega))
      rw [hwin b (b + (j + 1)) (a - b) (by omega), show b + (j + 1) - b = j + 1 by omega,
        show b + (a - b) = a by omega]
      omega
