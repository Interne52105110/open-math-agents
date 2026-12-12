import OMAStatements.S_mo_221660
import Mathlib

/-!
If an entry of `coneMul M N` is nonzero then some product `M i k * N k j` is nonzero, so the
supports of products are contained in finite unions of finite row/column supports.
The shift computations reduce each `finsum` to a single term with `finsum_eq_single`.
-/

open OMA.S_mo_221660 in
theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  have ex : ∀ (M N : ℕ → ℕ → A) (i j : ℕ), coneMul M N i j ≠ 0 →
      ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
    intro M N i j h
    by_contra hc
    apply h
    have hz : ∀ k, M i k * N k j = 0 := fun k => by
      by_cases hM : M i k = 0
      · rw [hM, zero_mul]
      · have hN : N k j = 0 := by
          by_contra hN
          exact hc ⟨k, hM, hN⟩
        rw [hN, mul_zero]
    unfold coneMul
    simp only [hz, finsum_zero]
  have hSS : coneMul (shift A) (shiftT A) = coneOne A := by
    funext i j
    unfold coneMul
    refine (finsum_eq_single (fun k => shift A i k * shiftT A k j) (i + 1) (fun k hk => ?_)).trans ?_
    · show shift A i k * shiftT A k j = 0
      rw [show shift A i k = 0 from if_neg hk, zero_mul]
    · show shift A i (i + 1) * shiftT A (i + 1) j = coneOne A i j
      rw [show shift A i (i + 1) = 1 from if_pos rfl, one_mul]
      by_cases hij : i = j
      · subst hij
        rw [show shiftT A (i + 1) i = 1 from if_pos rfl, show coneOne A i i = 1 from if_pos rfl]
      · rw [show shiftT A (i + 1) j = 0 from if_neg (by omega),
          show coneOne A i j = 0 from if_neg hij]
  have hval : ∀ i j, coneMul (shiftT A) (shift A) i j = shiftT A i (i - 1) * shift A (i - 1) j := by
    intro i j
    unfold coneMul
    refine finsum_eq_single (fun k => shiftT A i k * shift A k j) (i - 1) (fun k hk => ?_)
    show shiftT A i k * shift A k j = 0
    rw [show shiftT A i k = 0 from if_neg (by omega), zero_mul]
  refine ⟨?_, ?_, ⟨?_, ?_, hSS, ?_, ?_⟩⟩
  · intro M N hM hN
    constructor
    · intro i
      refine ((hM.1 i).biUnion (fun k _ => hN.1 k)).subset (fun j hj => ?_)
      obtain ⟨k, h1, h2⟩ := ex M N i j hj
      exact Set.mem_biUnion (x := k) h1 h2
    · intro j
      refine ((hN.2 j).biUnion (fun k _ => hM.2 k)).subset (fun i hi => ?_)
      obtain ⟨k, h1, h2⟩ := ex M N i j hi
      exact Set.mem_biUnion (x := k) h2 h1
  · intro M N hM hN
    constructor
    · refine (hN.biUnion (fun p _ => (hM.2 p.1).prod (Set.finite_singleton p.2))).subset ?_
      rintro ⟨i, j⟩ hij
      obtain ⟨k, h1, h2⟩ := ex M N i j hij
      exact Set.mem_biUnion (x := (k, j)) h2 ⟨h1, rfl⟩
    · refine (hN.biUnion (fun p _ => (Set.finite_singleton p.1).prod (hM.1 p.2))).subset ?_
      rintro ⟨i, j⟩ hij
      obtain ⟨k, h1, h2⟩ := ex N M i j hij
      exact Set.mem_biUnion (x := (i, k)) h1 ⟨rfl, h2⟩
  · constructor
    · intro i
      refine (Set.finite_singleton (i + 1)).subset (fun j hj => ?_)
      by_contra h
      rw [Set.mem_singleton_iff] at h
      exact hj (if_neg h)
    · intro j
      refine (Set.finite_singleton (j - 1)).subset (fun i hi => ?_)
      by_contra h
      rw [Set.mem_singleton_iff] at h
      exact hi (if_neg (by omega))
  · constructor
    · intro i
      refine (Set.finite_singleton (i - 1)).subset (fun j hj => ?_)
      by_contra h
      rw [Set.mem_singleton_iff] at h
      exact hj (if_neg (by omega))
    · intro j
      refine (Set.finite_singleton (j + 1)).subset (fun i hi => ?_)
      by_contra h
      rw [Set.mem_singleton_iff] at h
      exact hi (if_neg h)
  · refine (Set.finite_singleton ((0 : ℕ), (0 : ℕ))).subset ?_
    rintro ⟨i, j⟩ hp
    by_contra hne
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at hne
    apply hp
    show coneOne A i j - coneMul (shiftT A) (shift A) i j = 0
    rw [hval]
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := fun h => hne ⟨rfl, h⟩
      rw [show coneOne A 0 j = 0 from if_neg (by omega),
        show shiftT A 0 (0 - 1) = 0 from if_neg (by omega), zero_mul, sub_zero]
    · rw [show shiftT A i (i - 1) = 1 from if_pos (by omega), one_mul]
      by_cases hij : i = j
      · subst hij
        rw [show coneOne A i i = 1 from if_pos rfl,
          show shift A (i - 1) i = 1 from if_pos (by omega), sub_self]
      · rw [show coneOne A i j = 0 from if_neg hij,
          show shift A (i - 1) j = 0 from if_neg (by omega), sub_zero]
  · intro _ heq
    have h := congrFun (congrFun heq 0) 0
    rw [hSS, hval, show coneOne A 0 0 = 1 from if_pos rfl,
      show shiftT A 0 (0 - 1) = 0 from if_neg (by omega), zero_mul] at h
    exact one_ne_zero h
