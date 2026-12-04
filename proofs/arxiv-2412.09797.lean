import OMAStatements.S_arxiv_2412_09797
import Mathlib

/-!
Forward half: move the prefix 1 2 ... i to the right letter by letter, using the
relations E i * s j = s (j+1) * E i (j < i) and s j * E i = E i * s j (i + 2 <= j),
where E i = s 1 * ... * s i. Backward half: apply the forward half in the opposite monoid.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  have key : ∀ (G : Type) [Monoid G] (n : ℕ) (σ : ℕ → G),
      (∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i) →
      (∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
        σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1)) →
      1 ≤ 2 * n → ∀ tail : List ℕ, (∀ i ∈ tail, 1 < i ∧ i ≤ 2 * n) →
      ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = tail.length + 1 ∧
        OMA.S_arxiv_2412_09797.eval σ w = OMA.S_arxiv_2412_09797.eval σ (1 :: tail) ∧
        OMA.S_arxiv_2412_09797.outcome n w := by
    intro G _ n σ hc hb hn
    have hE : ∀ i, ((List.range' 1 (i + 1)).map σ).prod
        = ((List.range' 1 i).map σ).prod * σ (i + 1) := by
      intro i
      rw [List.range'_1_concat, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Nat.add_comm 1 i]
    have hA : ∀ i j, i + 2 ≤ j → j ≤ 2 * n →
        σ j * ((List.range' 1 i).map σ).prod = ((List.range' 1 i).map σ).prod * σ j := by
      intro i
      induction i with
      | zero => intro j _ _; simp
      | succ k ih =>
        intro j h1 h2
        rw [hE, ← mul_assoc, ih j (by omega) h2, mul_assoc, mul_assoc,
          hc (k + 1) j (by omega) h2 (by omega)]
    have hB : ∀ j, 1 ≤ j → ∀ i, j + 1 ≤ i → i ≤ 2 * n →
        ((List.range' 1 i).map σ).prod * σ j = σ (j + 1) * ((List.range' 1 i).map σ).prod := by
      intro j hj i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro h2
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hb' := hb (j' + 1) hj h2
        have hA' := hA j' (j' + 1 + 1) (by omega) h2
        rw [hE, hE]
        simp only [mul_assoc] at hb' ⊢
        rw [hb', ← mul_assoc (List.map σ (List.range' 1 j')).prod (σ (j' + 1 + 1)), ← hA',
          mul_assoc]
      | succ i hi ih =>
        intro h2
        rw [hE, mul_assoc, ← hc j (i + 1) hj h2 (by omega),
          ← mul_assoc (List.map σ (List.range' 1 i)).prod (σ j), ih (by omega), mul_assoc]
    have P : ∀ (rest : List ℕ) (i : ℕ), 1 ≤ i → i ≤ 2 * n →
        (∀ x ∈ rest, 1 < x ∧ x ≤ 2 * n) →
        ∃ w, (∀ x ∈ w, 1 ≤ x ∧ x ≤ 2 * n) ∧ w.length = i + rest.length ∧
          (w.map σ).prod = ((List.range' 1 i ++ rest).map σ).prod ∧
          OMA.S_arxiv_2412_09797.outcome n w := by
      intro rest
      induction rest with
      | nil =>
        intro i hi1 hi2 _
        refine ⟨List.range' 1 i, ?_, by simp, by simp, Or.inl ⟨i, hi1, hi2, rfl⟩⟩
        intro x hx
        rw [List.mem_range'_1] at hx
        omega
      | cons j rest' ih =>
        intro i hi1 hi2 hr
        have hj := hr j List.mem_cons_self
        have hr' : ∀ x ∈ rest', 1 < x ∧ x ≤ 2 * n :=
          fun x hx => hr x (List.mem_cons_of_mem j hx)
        rcases (show j = i + 1 ∨ j = i ∨ i + 2 ≤ j ∨ j < i by omega) with h | h | h | h
        · subst h
          obtain ⟨w, hw1, hw2, hw3, hw4⟩ := ih (i + 1) (by omega) hj.2 hr'
          refine ⟨w, hw1, by simp only [List.length_cons]; omega, ?_, hw4⟩
          rw [hw3, List.range'_1_concat, List.append_assoc, List.singleton_append,
            Nat.add_comm 1 i]
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          subst h
          refine ⟨List.range' 1 (i' + 1) ++ (i' + 1) :: rest', ?_,
            by simp only [List.length_append, List.length_cons, List.length_range'], rfl,
            Or.inr (Or.inl ⟨List.range' 1 i', rest', i' + 1, by omega, hj.2, ?_⟩)⟩
          · intro x hx
            simp only [List.mem_append, List.mem_cons, List.mem_range'_1] at hx
            rcases hx with hx | hx | hx
            · omega
            · omega
            · have := hr' x hx
              omega
          · rw [List.range'_1_concat, List.append_assoc, List.singleton_append,
              Nat.add_comm 1 i']
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          refine ⟨j :: (List.range' 1 (i' + 1) ++ rest'), ?_, ?_, ?_,
            Or.inr (Or.inr ⟨[j], List.range' 2 i' ++ rest', rfl, by simp, ?_, ?_⟩)⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_append, List.mem_range'_1] at hx
            rcases hx with hx | hx | hx
            · omega
            · omega
            · have := hr' x hx
              omega
          · simp only [List.length_cons, List.length_append, List.length_range']
            omega
          · simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append]
            rw [← mul_assoc (σ j), hA (i' + 1) j h hj.2, mul_assoc]
          · simp only [List.mem_singleton]
            omega
          · intro hx
            rw [List.mem_append, List.mem_range'_1] at hx
            rcases hx with hx | hx
            · omega
            · have := hr' 1 hx
              omega
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          refine ⟨(j + 1) :: (List.range' 1 (i' + 1) ++ rest'), ?_, ?_, ?_,
            Or.inr (Or.inr ⟨[j + 1], List.range' 2 i' ++ rest', rfl, by simp, ?_, ?_⟩)⟩
          · intro x hx
            simp only [List.mem_cons, List.mem_append, List.mem_range'_1] at hx
            rcases hx with hx | hx | hx
            · omega
            · omega
            · have := hr' x hx
              omega
          · simp only [List.length_cons, List.length_append, List.length_range']
            omega
          · simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append]
            rw [← mul_assoc (σ (j + 1)), ← hB j (by omega) (i' + 1) (by omega) hi2, mul_assoc]
          · simp only [List.mem_singleton]
            omega
          · intro hx
            rw [List.mem_append, List.mem_range'_1] at hx
            rcases hx with hx | hx
            · omega
            · have := hr' 1 hx
              omega
    intro tail htail
    obtain ⟨w, h1, h2, h3, h4⟩ := P tail 1 le_rfl hn htail
    exact ⟨w, h1, by omega, h3, h4⟩
  intro G _ n σ hc hb hn tail htail
  refine ⟨key G n σ hc hb hn tail htail, ?_⟩
  obtain ⟨w', h1, h2, h3, h4⟩ := key Gᵐᵒᵖ n (fun k => MulOpposite.op (σ k))
    (fun i j hi hj hij => by
      simp only [← MulOpposite.op_mul]
      rw [hc i j hi hj hij])
    (fun i hi hi' => by
      simp only [← MulOpposite.op_mul]
      rw [← mul_assoc, ← mul_assoc, hb i hi hi'])
    hn tail.reverse (fun i hi => htail i (List.mem_reverse.mp hi))
  have key2 : ∀ l : List ℕ, MulOpposite.op ((l.map σ).prod)
      = (l.reverse.map (fun k => MulOpposite.op (σ k))).prod := by
    intro l
    rw [MulOpposite.op_list_prod, List.map_map, List.map_reverse]
    rfl
  refine ⟨w'.reverse, fun i hi => h1 i (List.mem_reverse.mp hi),
    by rw [List.length_reverse, h2, List.length_reverse], ?_,
    by rw [List.reverse_reverse]; exact h4⟩
  unfold OMA.S_arxiv_2412_09797.eval at h3 ⊢
  apply MulOpposite.op_injective
  rw [key2, key2, List.reverse_reverse, List.reverse_append, List.reverse_singleton]
  exact h3
