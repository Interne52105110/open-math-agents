import OMAStatements.S_mo_360691
import Mathlib

/-!
Descend additive functions through the quotient and use the defining relation
to telescope a filtration. For the Euler identity, rank-nullity expresses
the error in each degree as two terms which cancel in adjacent degrees.
-/

open OMA.S_mo_360691 in
theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ M _ μ
    have rel : IsScissorAdditive (scissorClass (X := X)) := by
      intro A C hC
      rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
      unfold scissorClass
      rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure ⟨A,C,hC,rfl⟩
    constructor
    · intro h
      have hk : scissorRel X ≤ (FreeAbelianGroup.lift μ).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨A,C,hC,rfl⟩
        change FreeAbelianGroup.lift μ _ = 0
        rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, h A C hC, add_sub_cancel_left, sub_self]
      let φ := QuotientAddGroup.lift (scissorRel X) (FreeAbelianGroup.lift μ) hk
      have hp (A : LocallyClosed X) : φ (scissorClass A) = μ A :=
        FreeAbelianGroup.lift_apply_of μ A
      refine ⟨φ,hp,?_⟩
      intro ψ hψ
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      intro A
      exact (hψ A).trans (hp A).symm
    · rintro ⟨φ,hφ,_⟩ A C hC
      simp only [← hφ, rel A C hC, map_add]
  · intro X _
    have rel : IsScissorAdditive (scissorClass (X := X)) := by
      intro A C hC
      rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
      unfold scissorClass
      rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure ⟨A,C,hC,rfl⟩
    let E : LocallyClosed X := ⟨∅, isClosed_empty.isLocallyClosed⟩
    have hz : scissorClass E = 0 := by
      have hh := rel E ∅ isClosed_empty
      simp [E] at hh
      exact hh
    refine ⟨hz, ?_, ?_⟩
    · intro A B ha hb
      have h := rel ⟨A ∪ B, (ha.union hb).isLocallyClosed⟩ B hb
      have k := rel ⟨A, ha.isLocallyClosed⟩ B hb
      have hd : (A ∪ B) \ B = A \ B := by ext x; simp
      have hi : (A ∪ B) ∩ B = B := by ext x; simp; exact Or.inr
      simp only [hd, hi] at h
      rw [h, k]
      abel
    · intro n Z hc h0 h
      let F (i : Fin (n+1)) := scissorClass (⟨Z i, (hc i).isLocallyClosed⟩ : LocallyClosed X)
      have hf : F 0 = 0 := by
        have he : (⟨Z 0, (hc 0).isLocallyClosed⟩ : LocallyClosed X) = E := Subtype.ext h0
        exact (congrArg scissorClass he).trans hz
      trans ∑ i : Fin n, (F i.succ - F i.castSucc)
      · rw [Finset.sum_sub_distrib]
        have he := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
        rw [hf, zero_add] at he
        change F (Fin.last n) = _
        rw [he, add_sub_cancel_left]
      · apply Finset.sum_congr rfl
        intro i _
        have hh := rel ⟨Z i.succ, (hc _).isLocallyClosed⟩ (Z i.castSucc) (hc _)
        simp only [Set.inter_eq_self_of_subset_right (h i)] at hh
        exact sub_eq_iff_eq_add.mpr hh
  · intro X _ _
    let μ (A : LocallyClosed X) := (Nat.card A.1 : ℤ)
    have h : IsScissorAdditive μ := by
      intro A C _
      change (A.1.ncard : ℤ) = ((A.1 \ C).ncard : ℤ) + (A.1 ∩ C).ncard
      rw [add_comm, ← Nat.cast_add, Set.ncard_inter_add_ncard_sdiff_eq_ncard]
    have hk : scissorRel X ≤ (FreeAbelianGroup.lift μ).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨A,C,hC,rfl⟩
      change FreeAbelianGroup.lift μ _ = 0
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, h A C hC, add_sub_cancel_left, sub_self]
    let φ := QuotientAddGroup.lift (scissorRel X) (FreeAbelianGroup.lift μ) hk
    have hp (A : LocallyClosed X) : φ (scissorClass A) = μ A :=
      FreeAbelianGroup.lift_apply_of μ A
    refine ⟨φ,hp,?_⟩
    intro ψ hψ
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro A
    exact (hψ A).trans (hp A).symm
  · intro X Y _ _ _ _ A B
    refine ⟨(A.2.preimage continuous_fst).inter (B.2.preimage continuous_snd), ?_⟩
    change ((A.1 ×ˢ B.1).ncard : ℤ) = (A.1.ncard : ℤ) * B.1.ncard
    rw [Set.ncard_prod, Nat.cast_mul]
  · intro K _ n U X Z _ _ _ _ _ _ _ _ _ α β δ ha hb hex hδ hα
    cases n with
    | zero => simp [eulerChar]
    | succ n =>
      let a (i : Fin (n+1)) : ℤ := (-1 : ℤ)^i.val * Module.finrank K (LinearMap.ker (α i))
      let b (i : Fin (n+1)) : ℤ := (-1 : ℤ)^i.val *
        ((Module.finrank K (Z i) : ℤ) - Module.finrank K (LinearMap.range (β i)))
      have a0 : a 0 = 0 := by
        have hin : Function.Injective (α 0) := ha (Nat.succ_pos n)
        simp [a, LinearMap.ker_eq_bot.mpr hin]
      have bn : b (Fin.last n) = 0 := by
        have hout : Function.Surjective (β (Fin.last n)) := hb (Nat.succ_pos n)
        have ht : LinearMap.range (β (Fin.last n)) = ⊤ := LinearMap.range_eq_top.mpr hout
        unfold b
        rw [ht, finrank_top, sub_self, mul_zero]
      have step (i : Fin n) : a i.succ + b i.castSucc = 0 := by
        have he := (δ i.castSucc i.succ.isLt).finrank_range_add_finrank_ker
        rw [← (hα i.castSucc i.succ.isLt).linearMap_ker_eq,
          (hδ i.castSucc i.succ.isLt).linearMap_ker_eq] at he
        have hd : (Module.finrank K (Z i.castSucc) : ℤ) -
            Module.finrank K (LinearMap.range (β i.castSucc)) =
            Module.finrank K (LinearMap.ker (α i.succ)) := by
          rw [sub_eq_iff_eq_add]
          exact_mod_cast he.symm
        unfold a b
        rw [hd, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      have cancel : (∑ i, a i) + ∑ i, b i = 0 := by
        rw [Fin.sum_univ_succ a, Fin.sum_univ_castSucc b, a0, bn, zero_add, add_zero,
          ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ => step i
      apply sub_eq_zero.mp
      rw [← neg_zero, ← cancel]
      unfold eulerChar
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h1 := (α i).finrank_range_add_finrank_ker
      have h2 := (β i).finrank_range_add_finrank_ker
      rw [(hex i).linearMap_ker_eq] at h2
      have he : (Module.finrank K (X i) : ℤ) =
          Module.finrank K (LinearMap.range (β i)) +
          (Module.finrank K (U i) : ℤ) - Module.finrank K (LinearMap.ker (α i)) := by omega
      unfold a b
      rw [he]
      ring
