import OMAStatements.S_mo_70307
import Mathlib

/-!
Restrict the ordinary bound to squares. For modulus 42, check the
upper bounds by residues and use starts 5 and 1 for the lower bounds.
-/

open OMA.S_mo_70307 in
theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  have shift (a n i : ℕ) (h : Nat.Coprime (a % n + i) n) :
      Nat.Coprime (a + i) n := by
    rw [Nat.coprime_iff_gcd_eq_one, ← ((Nat.mod_modEq a n).add_right i).gcd_eq]
    exact h
  have bound (n : ℕ) (hn : 0 < n) :
      0 < jac n ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ jac n ∧ Nat.Coprime (a + i) n := by
    refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ ∀ a : ℕ,
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}) ?_
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    intro a
    have hr := Nat.mod_lt a hn
    refine ⟨n - a % n + 1, by omega, by omega, shift _ _ _ ?_⟩
    rw [show a % n + (n - a % n + 1) = 1 + n * 1 by omega,
      Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  refine ⟨?_, le_antisymm ?_ ?_, ?_⟩
  · intro n hn
    unfold jacSq
    apply Nat.sInf_le
    exact ⟨(bound n hn).1, fun s => (bound n hn).2 (s ^ 2)⟩
  · unfold jac
    apply Nat.sInf_le
    refine ⟨by decide, ?_⟩
    intro a
    have tab : ∀ r : Fin 42, ∃ j : Fin 6, Nat.Coprime (r.val + (j.val + 1)) 42 := by
      decide +kernel
    obtain ⟨j, hj⟩ := tab ⟨a % 42, Nat.mod_lt _ (by decide)⟩
    exact ⟨j.val + 1, by omega, by omega, shift _ _ _ hj⟩
  · obtain ⟨i, hi, him, hc⟩ := (bound 42 (by decide)).2 5
    by_contra! h
    have hi' : i ≤ 5 := by omega
    interval_cases i <;> revert hc <;> decide
  · let S := {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42}
    have hu : 4 ∈ S := by
      refine ⟨by decide, ?_⟩
      intro a
      have tab : ∀ r : Fin 42, ∃ j : Fin 4, Nat.Coprime (r.val ^ 2 + (j.val + 1)) 42 := by
        decide +kernel
      obtain ⟨j, hj⟩ := tab ⟨a % 42, Nat.mod_lt _ (by decide)⟩
      refine ⟨j.val + 1, by omega, by omega, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one,
        ← (((Nat.mod_modEq a 42).pow 2).add_right (j.val + 1)).gcd_eq]
      exact hj
    change sInf S = 4
    refine le_antisymm (Nat.sInf_le hu) ?_
    have hm : sInf S ∈ S := Nat.sInf_mem ⟨4, hu⟩
    obtain ⟨i, hi, him, hc⟩ := hm.2 1
    by_contra! h
    have hi' : i ≤ 3 := by omega
    interval_cases i <;> revert hc <;> decide
