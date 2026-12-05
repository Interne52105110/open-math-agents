import OMAStatements.S_mo_308567
import Mathlib

/-!
An idempotent matrix of natural numbers is transitive (F a b * F b c ≤ F a c), has diagonal entries
at most one, and every positive entry factors through a fixed point l (F l l = 1); distinct fixed
points do not see each other. Splitting through the set of fixed points gives A * B = E, B * A = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308567.main := by
  intro I _ E hE
  classical
  have one : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → x * y ≤ z → 1 ≤ z := fun x y z hx hy h => by nlinarith
  have gen : ∀ F : Matrix I I ℕ, F * F = F →
      (∀ a b c, F a b * F b c ≤ F a c) ∧ (∀ j, F j j ≤ 1) ∧
      (∀ i j, 1 ≤ F i j → ∃ l, F l l = 1 ∧ 1 ≤ F i l ∧ 1 ≤ F l j) := by
    intro F hF
    have hs : ∀ a c, ∑ b, F a b * F b c = F a c := fun a c => by
      rw [← Matrix.mul_apply, hF]
    have trans : ∀ a b c, F a b * F b c ≤ F a c := by
      intro a b c
      rw [← hs a c]
      exact Finset.single_le_sum (f := fun b => F a b * F b c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)
    have le1 : ∀ j, F j j ≤ 1 := by
      intro j
      have h := trans j j j
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have dense : ∀ a c, 1 ≤ F a c → ∃ b, 1 ≤ F a b ∧ 1 ≤ F b c := by
      intro a c h
      have hne : ∑ b, F a b * F b c ≠ 0 := by rw [hs]; omega
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hb
      exact ⟨b, by omega, by omega⟩
    have ind : ∀ n : ℕ, ∀ j, (Finset.univ.filter fun a => 1 ≤ F a j).card ≤ n →
        ∀ i, 1 ≤ F i j → ∃ l, F l l = 1 ∧ 1 ≤ F i l ∧ 1 ≤ F l j := by
      intro n
      induction n with
      | zero =>
        intro j hj i hij
        have : 0 < (Finset.univ.filter fun a => 1 ≤ F a j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        omega
      | succ n ih =>
        intro j hj i hij
        by_cases hjj : F j j = 1
        · exact ⟨j, hjj, hij, by omega⟩
        obtain ⟨l1, h1, h2⟩ := dense i j hij
        by_cases hl1 : F l1 l1 = 1
        · exact ⟨l1, hl1, h1, h2⟩
        have hl0 : F l1 l1 = 0 := by have := le1 l1; omega
        have hlt : (Finset.univ.filter fun a => 1 ≤ F a l1).card <
            (Finset.univ.filter fun a => 1 ≤ F a j).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨l1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
            intro hm
            have := (Finset.mem_filter.mp hm).2
            omega
          · intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              one _ _ _ (Finset.mem_filter.mp ha).2 h2 (trans a l1 j)⟩
        obtain ⟨l, hl, hil, hll1⟩ := ih l1 (by omega) i h1
        exact ⟨l, hl, hil, one _ _ _ hll1 h2 (trans l l1 j)⟩
    exact ⟨trans, le1, fun i j h => ind _ j le_rfl i h⟩
  obtain ⟨trans, le1, key⟩ := gen E hE
  have hsum : ∀ a c, ∑ b, E a b * E b c = E a c := fun a c => by rw [← Matrix.mul_apply, hE]
  have hoff : ∀ l l', E l l = 1 → E l' l' = 1 → l ≠ l' → E l l' = 0 := by
    intro l l' hl hl' hne
    have h1 : ∑ k ∈ ({l, l'} : Finset I), E l k * E k l' = 2 * E l l' := by
      rw [Finset.sum_pair hne, hl, hl']
      ring
    have h2 : ∑ k ∈ ({l, l'} : Finset I), E l k * E k l' ≤ ∑ k, E l k * E k l' :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [h1, hsum] at h2
    omega
  have hT : E.transpose * E.transpose = E.transpose := by rw [← Matrix.transpose_mul, hE]
  have hstar : ∀ i j k, E j j = 0 → 1 ≤ E i j → 1 ≤ E j k → False := by
    intro i j k hjj hij hjk
    obtain ⟨l, hl, _, hlj⟩ := key i j hij
    obtain ⟨l', hl', _, hl'j⟩ := (gen E.transpose hT).2.2 k j hjk
    rw [Matrix.transpose_apply] at hl' hl'j
    by_cases h : l = l'
    · subst h
      have := one _ _ _ hl'j hlj (trans j l j)
      omega
    · have := one _ _ _ hlj hl'j (trans l j l')
      have := hoff l l' hl hl' h
      omega
  refine ⟨{j : I // E j j = 1}, inferInstance, inferInstance, Matrix.of fun i j => E i j,
    Matrix.of fun j i => E j i,
    ?_, ?_⟩
  · ext i k
    rw [Matrix.mul_apply]
    show ∑ j : {j : I // E j j = 1}, E i j * E j k = E i k
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => E j j = 1) (by simp)
      (fun j => E i j * E j k), Finset.sum_filter_of_ne, hsum]
    intro j _ hne
    have hne' : E i j * E j k ≠ 0 := hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne'
    by_contra hc
    have h0 : E j j = 0 := by have := le1 j; omega
    exact hstar i j k h0 (by omega) (by omega)
  · ext j j'
    rw [Matrix.mul_apply]
    show ∑ i, E (j : I) i * E i (j' : I) = _
    rw [hsum, Matrix.one_apply]
    split_ifs with h
    · rw [h]
      exact j'.2
    · exact hoff j j' j.2 j'.2 (fun h' => h (Subtype.ext h'))
