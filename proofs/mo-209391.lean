import OMAStatements.S_mo_209391
import Mathlib

/-!
In a compact Hausdorff space the range of a continuous self-map is compact, hence closed, so
a dense range is the whole space and the map is surjective. On the naturals with the cofinite
topology the successor map is injective, continuous (preimages of finite sets are finite) and
open (the complement of the image of a cofinite set is finite), hence an embedding. Its range
misses zero, and it meets every nonempty open set because such a set contains all large
numbers.
-/

private lemma mo_209391_cofinite :
    OMA.S_mo_209391.ProperDenseCopy (CofiniteTopology ℕ) := by
  obtain ⟨e, -⟩ : ∃ e : ℕ ≃ CofiniteTopology ℕ, True := ⟨CofiniteTopology.of, trivial⟩
  obtain ⟨f, hf⟩ : ∃ f : CofiniteTopology ℕ → CofiniteTopology ℕ,
      ∀ m : ℕ, f (e m) = e (m + 1) :=
    ⟨fun x => e (e.symm x + 1), fun m => by
      show e (e.symm (e m) + 1) = e (m + 1)
      rw [Equiv.symm_apply_apply]⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [hf, hf] at hxy
    have hab : a + 1 = b + 1 := e.injective hxy
    exact congrArg e (Nat.add_right_cancel hab)
  have hcont : Continuous f := by
    refine continuous_def.2 fun s hs => ?_
    rw [CofiniteTopology.isOpen_iff'] at hs ⊢
    rcases hs with rfl | hfin
    · exact Or.inl Set.preimage_empty
    · refine Or.inr ?_
      rw [← Set.preimage_compl]
      exact hfin.preimage hinj.injOn
  have hopen : IsOpenMap f := by
    intro U hU
    rw [CofiniteTopology.isOpen_iff] at hU ⊢
    intro hne
    have hfin : (Uᶜ).Finite := hU hne.of_image
    refine ((hfin.image f).insert (e 0)).subset ?_
    intro y hy
    obtain ⟨n, rfl⟩ := e.surjective y
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Set.mem_insert _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact Set.mem_insert_of_mem _ ⟨e m, fun hmem => hy ⟨e m, hmem, hf m⟩, hf m⟩
  have hdense : DenseRange f := by
    refine dense_iff_inter_open.2 fun U hU hne => ?_
    rw [CofiniteTopology.isOpen_iff] at hU
    obtain ⟨M, hM⟩ := ((hU hne).image e.symm).bddAbove
    refine ⟨e (M + 1), ?_, e M, hf M⟩
    by_contra hnot
    have hle : M + 1 ≤ M := hM ⟨e (M + 1), hnot, e.symm_apply_apply (M + 1)⟩
    omega
  have hns : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (e 0)
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [hf] at hx
    have h1 : a + 1 = 0 := e.injective hx
    omega
  exact ⟨f, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    hopen).isEmbedding, hdense, hns⟩

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  refine ⟨?_, mo_209391_cofinite⟩
  rintro X _ _ ⟨f, hemb, hdense, hns⟩ hT2
  apply hns
  have hclosed : IsClosed (Set.range f) := (isCompact_range hemb.continuous).isClosed
  have hrange : Set.range f = Set.univ := by
    rw [← hclosed.closure_eq]
    exact hdense.closure_range
  exact Set.range_eq_univ.1 hrange
