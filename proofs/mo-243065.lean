import OMAStatements.S_mo_243065
import Mathlib

/-!
The graph is bipartite for the colouring given by the parity of the sum of the letters:
commutations keep this sum, braid moves change it by one. A walk moving only along edges
alternates colours, so at every time its mass sits on one class, whereas a stationary
distribution puts mass 1/2 on each class; hence the total variation distance is at least 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  intro n b _ _ P π _ hrow hedge _ hπ1 hstat a t evolve start
  obtain ⟨S, hS⟩ : ∃ S : List (Fin n) → ℕ, ∀ w, S w = (w.map (fun i : Fin n => i.val)).sum :=
    ⟨_, fun _ => rfl⟩
  have S1 : ∀ x y : OMA.S_mo_243065.Word n, OMA.S_mo_243065.Comm x y → S x = S y := by
    rintro x y ⟨l, r, i, j, -, rfl, rfl⟩
    simp only [hS, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  have S2 : ∀ x y : OMA.S_mo_243065.Word n, OMA.S_mo_243065.Triple x y → S y = S x + 1 := by
    rintro x y ⟨l, r, i, j, hij, rfl, rfl⟩
    simp only [hS, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  have S3 : ∀ x y : OMA.S_mo_243065.Word n, Relation.EqvGen OMA.S_mo_243065.Comm x y →
      S x = S y := by
    intro x y h
    induction h with
    | rel _ _ h => exact S1 _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨c, hc⟩ : ∃ c : OMA.S_mo_243065.V b → Bool, ∀ x : OMA.S_mo_243065.H b,
      c (Quotient.mk (OMA.S_mo_243065.commSetoid b) x) = decide (S x.val % 2 = 1) :=
    ⟨Quotient.lift (fun x : OMA.S_mo_243065.H b => decide (S x.val % 2 = 1))
      (fun x y h => by
        have h' : Relation.EqvGen OMA.S_mo_243065.Comm x.val y.val := h
        rw [S3 _ _ h']), fun _ => rfl⟩
  have E : ∀ u v, OMA.S_mo_243065.Edge u v → c u ≠ c v := by
    rintro u v ⟨x, y, rfl, rfl, h⟩
    rw [hc, hc]
    intro heq
    have h2 := decide_eq_decide.mp heq
    rcases h with h | h
    · have := S2 _ _ h
      omega
    · have := S2 _ _ h
      omega
  have R : ∀ u κ, ∑ v ∈ Finset.univ.filter (fun v => c v = κ), P u v =
      if c u = κ then 0 else 1 := by
    intro u κ
    split_ifs with hu
    · apply Finset.sum_eq_zero
      intro v hv
      rw [Finset.mem_filter] at hv
      exact hedge u v (fun he => E u v he (hu.trans hv.2.symm))
    · have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => c v = κ) (P u)
      have hz : ∑ v ∈ Finset.univ.filter (fun v => ¬ c v = κ), P u v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hv2 := (Finset.mem_filter.mp hv).2
        refine hedge u v (fun he => E u v he ?_)
        revert hu hv2
        cases c u <;> cases c v <;> cases κ <;> decide
      linarith [hrow u]
  have K1 : ∀ (μ : OMA.S_mo_243065.V b → ℝ) κ,
      ∑ v ∈ Finset.univ.filter (fun v => c v = κ), evolve μ v =
        ∑ v ∈ Finset.univ.filter (fun v => c v = !κ), μ v := by
    intro μ κ
    show ∑ v ∈ Finset.univ.filter (fun v => c v = κ), ∑ u, μ u * P u v = _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, R]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    cases c u <;> cases κ <;> simp
  have hev : evolve π = π := funext fun v => hstat v
  have Kπ : ∀ κ, ∑ v ∈ Finset.univ.filter (fun v => c v = κ), π v = 1 / 2 := by
    have h1 := K1 π true
    rw [hev, Bool.not_true] at h1
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => c v = true) π
    simp only [Bool.not_eq_true] at hsplit
    intro κ
    cases κ
    · linarith
    · linarith
  have K3 : ∀ s : ℕ, ∃ κ, ∑ v ∈ Finset.univ.filter (fun v => c v = κ), (evolve^[s] start) v = 1 ∧
      ∑ v ∈ Finset.univ.filter (fun v => c v = !κ), (evolve^[s] start) v = 0 := by
    intro s
    induction s with
    | zero =>
      refine ⟨c a, ?_, ?_⟩
      · show ∑ v ∈ Finset.univ.filter (fun v => c v = c a), start v = 1
        rw [Finset.sum_eq_single a]
        · show (if a = a then (1 : ℝ) else 0) = 1
          exact if_pos rfl
        · intro v _ hv
          show (if v = a then (1 : ℝ) else 0) = 0
          exact if_neg hv
        · intro ha
          exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)).elim
      · show ∑ v ∈ Finset.univ.filter (fun v => c v = !c a), start v = 0
        apply Finset.sum_eq_zero
        intro v hv
        have hv2 := (Finset.mem_filter.mp hv).2
        show (if v = a then (1 : ℝ) else 0) = 0
        refine if_neg ?_
        rintro rfl
        revert hv2
        cases c v <;> decide
    | succ s ih =>
      obtain ⟨κ, h1, h0⟩ := ih
      refine ⟨!κ, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', K1, Bool.not_not]
        exact h1
      · rw [Function.iterate_succ_apply', K1, Bool.not_not]
        exact h0
  obtain ⟨κ, h1, h0⟩ := K3 t
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => c v = κ)
    (fun v => |(evolve^[t] start) v - π v|)
  have hf : Finset.univ.filter (fun v => ¬ c v = κ) = Finset.univ.filter (fun v => c v = !κ) := by
    apply Finset.filter_congr
    intro v _
    cases c v <;> cases κ <;> simp
  rw [hf] at hsplit
  have a1 := Finset.abs_sum_le_sum_abs (fun v => (evolve^[t] start) v - π v)
    (Finset.univ.filter (fun v => c v = κ))
  have a2 := Finset.abs_sum_le_sum_abs (fun v => (evolve^[t] start) v - π v)
    (Finset.univ.filter (fun v => c v = !κ))
  rw [Finset.sum_sub_distrib, h1, Kπ] at a1
  rw [Finset.sum_sub_distrib, h0, Kπ] at a2
  have e1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_pos] <;> norm_num
  have e2 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_neg] <;> norm_num
  show 1 / 2 ≤ (∑ v, |(evolve^[t] start) v - π v|) / 2
  linarith
