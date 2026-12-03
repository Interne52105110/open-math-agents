import OMAStatements.S_mo_501512
import Mathlib

/-!
A null section is the same as a sequence of continuous maps S → M that vanishes from some
index on (S compact, M discrete; tube lemma for one direction). The solution of
y n - a y (n+1) = x n is the finite sum y n = sum over k < N of a^k x (n+k), and uniqueness
follows by downward induction since the difference of two solutions eventually vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501512.main := by
  intro R M S _ _ _ _ _ _ _ a x hx
  have hA : ∀ f : ℕ → S → M, OMA.S_mo_501512.NullSection f →
      (∀ n, Continuous (f n)) ∧ ∃ N, ∀ n, N ≤ n → ∀ s, f n s = 0 := by
    intro f hf
    refine ⟨fun n => ?_, ?_⟩
    · exact hf.comp (continuous_id.prodMk continuous_const :
        Continuous fun s : S => (s, ((n : ℕ) : OnePoint ℕ)))
    · have hU : IsOpen ((fun p : S × OnePoint ℕ => p.2.elim 0 (fun n => f n p.1)) ⁻¹'
          ({0} : Set M)) := (isOpen_discrete _).preimage hf
      have hsub : (Set.univ : Set S) ×ˢ ({OnePoint.infty} : Set (OnePoint ℕ)) ⊆
          (fun p : S × OnePoint ℕ => p.2.elim 0 (fun n => f n p.1)) ⁻¹' ({0} : Set M) := by
        rintro ⟨s, z⟩ ⟨-, hz⟩
        have hz' : z = OnePoint.infty := hz
        subst hz'
        rfl
      obtain ⟨u, v, -, hv, hu, hvinf, huv⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hU hsub
      have hinf : (OnePoint.infty : OnePoint ℕ) ∈ v := hvinf rfl
      have hfin := ((OnePoint.isOpen_iff_of_mem hinf).1 hv).2.finite_of_discrete
      obtain ⟨B, hB⟩ := hfin.bddAbove
      refine ⟨B + 1, fun n hn s => ?_⟩
      have hnv : ((n : ℕ) : OnePoint ℕ) ∈ v := by
        by_contra h
        have := hB (show n ∈ (((↑) : ℕ → OnePoint ℕ) ⁻¹' v)ᶜ from h)
        omega
      exact huv (Set.mk_mem_prod (hu (Set.mem_univ s)) hnv)
  have hB : ∀ f : ℕ → S → M, (∀ n, Continuous (f n)) →
      (∃ N, ∀ n, N ≤ n → ∀ s, f n s = 0) → OMA.S_mo_501512.NullSection f := by
    rintro f hc ⟨N, hN⟩
    unfold OMA.S_mo_501512.NullSection
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z⟩
    induction z using OnePoint.rec with
    | infty =>
      have hO : IsOpen {q : S × OnePoint ℕ |
          q.2 ∉ (((↑) : ℕ → OnePoint ℕ) '' {n : ℕ | n < N})} := by
        have : IsClosed (((↑) : ℕ → OnePoint ℕ) '' {n : ℕ | n < N}) :=
          ((Set.finite_lt_nat N).image _).isClosed
        exact this.isOpen_compl.preimage continuous_snd
      have hmem : (s, (OnePoint.infty : OnePoint ℕ)) ∈ {q : S × OnePoint ℕ |
          q.2 ∉ (((↑) : ℕ → OnePoint ℕ) '' {n : ℕ | n < N})} :=
        OnePoint.infty_notMem_image_coe
      refine (continuousAt_const (y := (0 : M))).congr ?_
      filter_upwards [hO.mem_nhds hmem] with q hq
      obtain ⟨t, w⟩ := q
      induction w using OnePoint.rec with
      | infty => rfl
      | coe m =>
        have hm : N ≤ m := by
          by_contra h
          exact hq ⟨m, Nat.lt_of_not_le h, rfl⟩
        exact (hN m hm t).symm
    | coe m =>
      have hO : IsOpen {q : S × OnePoint ℕ | q.2 = (m : OnePoint ℕ)} := by
        have : IsOpen ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
          rw [← Set.image_singleton]
          exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
        exact this.preimage continuous_snd
      refine ((hc m).comp continuous_fst).continuousAt.congr ?_
      filter_upwards [hO.mem_nhds rfl] with q hq
      obtain ⟨t, w⟩ := q
      have hq' : w = (m : OnePoint ℕ) := hq
      subst hq'
      rfl
  obtain ⟨hc, N, hN⟩ := hA x hx
  have tele : ∀ (s : S) (K n : ℕ),
      (∑ k ∈ Finset.range K, a ^ k • x (n + k) s) -
        a • (∑ k ∈ Finset.range K, a ^ k • x (n + 1 + k) s) = x n s - a ^ K • x (n + K) s := by
    intro s K
    induction K with
    | zero => intro n; simp
    | succ K ih =>
      intro n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add, smul_smul, ← pow_succ',
        show n + 1 + K = n + (K + 1) by omega]
      calc _ = ((∑ k ∈ Finset.range K, a ^ k • x (n + k) s) -
            a • (∑ k ∈ Finset.range K, a ^ k • x (n + 1 + k) s)) + a ^ K • x (n + K) s -
            a ^ (K + 1) • x (n + (K + 1)) s := by abel
        _ = _ := by rw [ih]; abel
  have hyz : ∀ n, N ≤ n → ∀ s,
      (∑ k ∈ Finset.range N, a ^ k • x (n + k) s) = 0 := by
    intro n hn s
    exact Finset.sum_eq_zero fun k _ => by rw [hN (n + k) (by omega) s, smul_zero]
  have heq : ∀ n s, (∑ k ∈ Finset.range N, a ^ k • x (n + k) s) -
      a • (∑ k ∈ Finset.range N, a ^ k • x (n + 1 + k) s) = x n s := by
    intro n s
    rw [tele, hN (n + N) (by omega) s, smul_zero, sub_zero]
  refine ⟨fun n s => ∑ k ∈ Finset.range N, a ^ k • x (n + k) s, ⟨?_, heq⟩, ?_⟩
  · refine hB _ (fun n => ?_) ⟨N, hyz⟩
    exact continuous_finsetSum _ fun k _ =>
      (continuous_of_discreteTopology (f := fun m : M => a ^ k • m)).comp (hc (n + k))
  · rintro y' ⟨hy', heq'⟩
    obtain ⟨-, N', hN'⟩ := hA y' hy'
    have key : ∀ j n s, N + N' ≤ n + j →
        y' n s = ∑ k ∈ Finset.range N, a ^ k • x (n + k) s := by
      intro j
      induction j with
      | zero =>
        intro n s hn
        rw [hN' n (by omega) s, hyz n (by omega) s]
      | succ j ih =>
        intro n s hn
        calc y' n s = (y' n s - a • y' (n + 1) s) + a • y' (n + 1) s := (sub_add_cancel _ _).symm
          _ = ((∑ k ∈ Finset.range N, a ^ k • x (n + k) s) -
                a • (∑ k ∈ Finset.range N, a ^ k • x (n + 1 + k) s)) +
                a • (∑ k ∈ Finset.range N, a ^ k • x (n + 1 + k) s) := by
            rw [heq' n s, heq n s, ih (n + 1) s (by omega)]
          _ = _ := sub_add_cancel _ _
    funext n s
    exact key (N + N') n s (by omega)
