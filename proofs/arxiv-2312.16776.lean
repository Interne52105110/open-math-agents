import OMAStatements.S_arxiv_2312_16776
import Mathlib

/-!
Case analysis on whether i and j belong to S (with i ≠ j). One step of step i j either erases j
(when i, j ∈ S), inserts i (when j ∈ S, i ∉ S) or gives none (when j ∉ S); iterating from none
stays none, so the string lengths are 0, 1 or 2 as computed by lengthUp. The partial inverse
property and the weight identities follow from Finset.insert_erase and Finset.erase_insert.
-/

open OMA.S_arxiv_2312_16776 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S _
  dsimp only
  have hne : i ≠ j := by
    intro h
    rw [h] at hij
    omega
  have hnone : ∀ (a b : Fin n) (k : ℕ), (step a b)^[k] none = none := by
    intro a b k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hG : ∀ (g : Option (Finset (Fin n)) → Option (Finset (Fin n))) (x : Option (Finset (Fin n)))
      (m : ℕ), (∀ k, g^[k] none = none) → g^[m] x ≠ none → g^[m + 1] x = none →
      IsGreatest {k : ℕ | g^[k] x ≠ none} m := by
    intro g x m hn h1 h2
    refine ⟨h1, fun k hk => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hlt
    have hk' : g^[d + (m + 1)] x ≠ none := hk
    exact hk' (by rw [Function.iterate_add_apply, h2, hn])
  have hN : ∀ (a b : Fin n) (T : Finset (Fin n)), b ∉ T → step a b (some T) = none := by
    intro a b T hb
    simp [step, hb]
  have h1 : ∀ (a b : Fin n) (T : Finset (Fin n)), b ∈ T → a ∈ T →
      step a b (some T) = some (T.erase b) := by
    intro a b T hb ha
    simp [step, ha, hb]
  have h2 : ∀ (a b : Fin n) (T : Finset (Fin n)), b ∈ T → a ∉ T →
      step a b (some T) = some (insert a T) := by
    intro a b T hb ha
    simp [step, ha, hb]
  have hinv : ∀ (a b : Fin n) (T C : Finset (Fin n)), step a b (some C) = some T →
      b ∈ C ∧ ((a ∈ C ∧ T = C.erase b) ∨ (a ∉ C ∧ T = insert a C)) := by
    intro a b T C h
    simp only [step] at h
    split_ifs at h with hb ha
    · exact ⟨hb, Or.inl ⟨ha, (Option.some.inj h).symm⟩⟩
    · exact ⟨hb, Or.inr ⟨ha, (Option.some.inj h).symm⟩⟩
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · -- i ∈ S, j ∈ S
    have hε : lengthUp i j S = 1 := by simp [lengthUp, hi, hj]
    have hφ : lengthUp j i S = 1 := by simp [lengthUp, hi, hj]
    have eS : step i j (some S) = some (S.erase j) := h1 i j S hj hi
    have fS : step j i (some S) = some (S.erase i) := h1 j i S hi hj
    rw [hε, hφ]
    refine ⟨hG _ _ _ (hnone i j) ?_ ?_, hG _ _ _ (hnone j i) ?_ ?_, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · show step i j (some S) ≠ none
      rw [eS]
      exact Option.some_ne_none _
    · show step i j (step i j (some S)) = none
      rw [eS, hN i j _ (Finset.notMem_erase j S)]
    · show step j i (some S) ≠ none
      rw [fS]
      exact Option.some_ne_none _
    · show step j i (step j i (some S)) = none
      rw [fS, hN j i _ (Finset.notMem_erase i S)]
    · simp [weight, hi, hj]
    · intro C h
      rw [eS, fS] at h
      rcases h with h | h <;> obtain rfl := Option.some.inj h
      · exact ⟨i, Finset.mem_erase.2 ⟨hne, hi⟩⟩
      · exact ⟨j, Finset.mem_erase.2 ⟨hne.symm, hj⟩⟩
    · intro C
      rw [eS]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · obtain rfl := Option.some.inj h
        rw [h2 j i _ (Finset.mem_erase.2 ⟨hne, hi⟩) (Finset.notMem_erase j S),
          Finset.insert_erase hj]
      · rcases hinv j i S C h with ⟨_, ⟨_, rfl⟩ | ⟨hjC, rfl⟩⟩
        · exact absurd hi (Finset.notMem_erase i C)
        · rw [Finset.erase_insert hjC]
      · obtain rfl := Option.some.inj h
        rw [if_neg (by decide)]
        funext k
        by_cases hk : k = j
        · subst hk
          simp [weight, hj]
        · simp [weight, hk]
  · -- i ∈ S, j ∉ S
    have hε : lengthUp i j S = 0 := by simp [lengthUp, hj]
    have hφ : lengthUp j i S = 2 := by simp [lengthUp, hi, hj]
    have eS : step i j (some S) = none := hN i j S hj
    have fS : step j i (some S) = some (insert j S) := h2 j i S hi hj
    have fS2 : step j i (some (insert j S)) = some ((insert j S).erase i) :=
      h1 j i _ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self j S)
    rw [hε, hφ]
    refine ⟨hG _ _ _ (hnone i j) ?_ ?_, hG _ _ _ (hnone j i) ?_ ?_, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · exact Option.some_ne_none _
    · exact eS
    · show step j i (step j i (some S)) ≠ none
      rw [fS, fS2]
      exact Option.some_ne_none _
    · show step j i (step j i (step j i (some S))) = none
      rw [fS, fS2, hN j i _ (Finset.notMem_erase i _)]
    · simp [weight, hi, hj]
    · intro C h
      rw [eS, fS] at h
      rcases h with h | h
      · exact absurd h (by simp)
      · obtain rfl := Option.some.inj h
        exact ⟨j, Finset.mem_insert_self j S⟩
    · intro C
      rw [eS]
      refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun h => absurd h (by simp)⟩
      rcases hinv j i S C h with ⟨_, ⟨hjC, rfl⟩ | ⟨_, rfl⟩⟩
      · exact absurd (Finset.mem_erase.2 ⟨hne.symm, hjC⟩) hj
      · exact absurd (Finset.mem_insert_self j C) hj
  · -- i ∉ S, j ∈ S
    have hε : lengthUp i j S = 2 := by simp [lengthUp, hi, hj]
    have hφ : lengthUp j i S = 0 := by simp [lengthUp, hi]
    have eS : step i j (some S) = some (insert i S) := h2 i j S hj hi
    have eS2 : step i j (some (insert i S)) = some ((insert i S).erase j) :=
      h1 i j _ (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i S)
    have fS : step j i (some S) = none := hN j i S hi
    rw [hε, hφ]
    refine ⟨hG _ _ _ (hnone i j) ?_ ?_, hG _ _ _ (hnone j i) ?_ ?_, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · show step i j (step i j (some S)) ≠ none
      rw [eS, eS2]
      exact Option.some_ne_none _
    · show step i j (step i j (step i j (some S))) = none
      rw [eS, eS2, hN i j _ (Finset.notMem_erase j _)]
    · exact Option.some_ne_none _
    · exact fS
    · simp [weight, hi, hj]
    · intro C h
      rw [eS, fS] at h
      rcases h with h | h
      · obtain rfl := Option.some.inj h
        exact ⟨i, Finset.mem_insert_self i S⟩
      · exact absurd h (by simp)
    · intro C
      rw [eS]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · obtain rfl := Option.some.inj h
        rw [h1 j i _ (Finset.mem_insert_self i S) (Finset.mem_insert_of_mem hj),
          Finset.erase_insert hi]
      · rcases hinv j i S C h with ⟨hiC, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        · rw [Finset.insert_erase hiC]
        · exact absurd (Finset.mem_insert_of_mem hiC) hi
      · obtain rfl := Option.some.inj h
        rw [if_pos ⟨1, rfl⟩]
        funext k
        by_cases hk : k = i
        · subst hk
          simp [weight, hi]
        · simp [weight, hk]
  · -- i ∉ S, j ∉ S
    have hε : lengthUp i j S = 0 := by simp [lengthUp, hj]
    have hφ : lengthUp j i S = 0 := by simp [lengthUp, hi]
    have eS : step i j (some S) = none := hN i j S hj
    have fS : step j i (some S) = none := hN j i S hi
    rw [hε, hφ]
    refine ⟨hG _ _ _ (hnone i j) ?_ ?_, hG _ _ _ (hnone j i) ?_ ?_, ⟨0, rfl⟩, ?_, ?_, ?_⟩
    · exact Option.some_ne_none _
    · exact eS
    · exact Option.some_ne_none _
    · exact fS
    · simp [weight, hi, hj]
    · intro C h
      rw [eS, fS] at h
      simp at h
    · intro C
      rw [eS]
      refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun h => absurd h (by simp)⟩
      rcases hinv j i S C h with ⟨_, ⟨hjC, rfl⟩ | ⟨_, rfl⟩⟩
      · exact absurd (Finset.mem_erase.2 ⟨hne.symm, hjC⟩) hj
      · exact absurd (Finset.mem_insert_self j C) hj
