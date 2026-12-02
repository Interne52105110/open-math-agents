import OMAStatements.S_arxiv_2308_02649
import Mathlib

/-!
Fix i < n, put j = σ i, and test σ on the pure character lam that is 1 at j, -1 at the mirror of
j and 0 elsewhere. The character lam composed with σ is pure with some constant w. Comparing the
pair (i, rev i) with the pair that σ sends onto the mirror of j, and using that lam only takes
values between -1 and 1 and takes the value -1 only at the mirror of j, forces σ (rev i) to be
the mirror of j, which is the claim.
-/

private lemma arxiv_2308_02649_aux (N : ℕ) (j j' : Fin N) (hne : j' ≠ j) :
    ∃ lam : Fin N → ℤ, lam j = 1 ∧ lam j' = -1 ∧ (∀ x, lam x = -1 → x = j') ∧
      (∀ x, lam x ≤ 1) ∧ (∀ x, -1 ≤ lam x) ∧ (∀ x, x ≠ j → x ≠ j' → lam x = 0) := by
  refine ⟨fun k => if k = j then 1 else if k = j' then -1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if j = j then (1 : ℤ) else if j = j' then -1 else 0) = 1
    exact if_pos rfl
  · show (if j' = j then (1 : ℤ) else if j' = j' then -1 else 0) = -1
    rw [if_neg hne, if_pos rfl]
  · intro x hx
    have hx' : (if x = j then (1 : ℤ) else if x = j' then -1 else 0) = -1 := hx
    by_cases h1 : x = j
    · rw [if_pos h1] at hx'
      omega
    · by_cases h2 : x = j'
      · exact h2
      · rw [if_neg h1, if_neg h2] at hx'
        omega
  · intro x
    show (if x = j then (1 : ℤ) else if x = j' then -1 else 0) ≤ 1
    split_ifs <;> omega
  · intro x
    show -1 ≤ (if x = j then (1 : ℤ) else if x = j' then -1 else 0)
    split_ifs <;> omega
  · intro x h1 h2
    show (if x = j then (1 : ℤ) else if x = j' then -1 else 0) = 0
    rw [if_neg h1, if_neg h2]

open OMA.S_arxiv_2308_02649 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  have hrevne : Fin.rev (σ i) ≠ σ i := by
    intro hx
    have h := congrArg Fin.val hx
    rw [Fin.val_rev] at h
    have hlt := (σ i).isLt
    omega
  obtain ⟨lam, hl1, hl2, hl3, hl4, hl5, hl6⟩ :=
    arxiv_2308_02649_aux (2 * n) (σ i) (Fin.rev (σ i)) hrevne
  have hpure : lam ∈ X0 n := by
    show ∃ w : ℤ, ∀ k : Fin (2 * n), (k : ℕ) < n → lam k + lam (Fin.rev k) = w
    refine ⟨0, fun k _ => ?_⟩
    by_cases h1 : k = σ i
    · have e1 : lam k = 1 := by
        rw [h1]
        exact hl1
      have e2 : lam (Fin.rev k) = -1 := by
        rw [h1]
        exact hl2
      omega
    · by_cases h2 : k = Fin.rev (σ i)
      · have e1 : lam k = -1 := by
          rw [h2]
          exact hl2
        have e2 : lam (Fin.rev k) = 1 := by
          rw [h2, Fin.rev_rev]
          exact hl1
        omega
      · have h3 : Fin.rev k ≠ σ i := fun h => h2 (by rw [← h, Fin.rev_rev])
        have h4 : Fin.rev k ≠ Fin.rev (σ i) := fun h => h1 (Fin.rev_injective h)
        have e1 := hl6 k h1 h2
        have e2 := hl6 (Fin.rev k) h3 h4
        omega
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ k : Fin (2 * n), (k : ℕ) < n →
      lam (σ k) + lam (σ (Fin.rev k)) = w := hσ lam hpure
  have hwi := hw i hi
  rw [hl1] at hwi
  have b2 := hl5 (σ (Fin.rev i))
  have key : lam (σ (Fin.rev i)) = -1 := by
    by_cases hm : ((σ.symm (Fin.rev (σ i)) : Fin (2 * n)) : ℕ) < n
    · have h := hw (σ.symm (Fin.rev (σ i))) hm
      rw [Equiv.apply_symm_apply, hl2] at h
      have b3 := hl4 (σ (Fin.rev (σ.symm (Fin.rev (σ i)))))
      omega
    · have hm' : ((Fin.rev (σ.symm (Fin.rev (σ i))) : Fin (2 * n)) : ℕ) < n := by
        rw [Fin.val_rev]
        have hlt := (σ.symm (Fin.rev (σ i))).isLt
        omega
      have h := hw (Fin.rev (σ.symm (Fin.rev (σ i)))) hm'
      rw [Fin.rev_rev, Equiv.apply_symm_apply, hl2] at h
      have b3 := hl4 (σ (Fin.rev (σ.symm (Fin.rev (σ i)))))
      omega
  have hfin : σ (Fin.rev i) = Fin.rev (σ i) := hl3 _ key
  rw [hfin, Fin.val_rev]
  have hlt := (σ i).isLt
  omega
