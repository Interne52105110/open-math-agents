import OMAStatements.S_mo_280674
import Mathlib

/-!
Pair the two orders of deleting indices by an involution.
Prepending an index splits the differential into its leading term
and a shorter alternating sum. Average this identity over the support
of the partition. Gluing uses agreement on pairs of open sets.
-/

open OMA.S_mo_280674 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M I V _ p c σ x
    simp only [cechDiff, Finset.smul_sum, smul_smul, ← pow_add]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun ij _ => (ij.1.succAbove ij.2, ij.2.predAbove ij.1))
      ?_ ?_ (fun _ _ => mem_univ _) ?_
    · rintro ⟨i,j⟩ _
      dsimp only
      have he : (σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
          (σ ∘ i.succAbove) ∘ j.succAbove := by
        funext k
        simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
      rw [he, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
    · rintro ⟨i,j⟩ _ _ e
      exact Fin.succAbove_ne i j (congrArg Prod.fst e)
    · rintro ⟨i,j⟩ _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
        (Fin.predAbove_predAbove_succAbove i j)
  · intro M I R V _ _ _ U ρ hρ
    refine ⟨?_, ?_, ?_⟩
    · intro f σ x
      simp [cechDiff, Fin.sum_univ_two, cechAug]
    · intro c hc
      have pair (i j : I) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
          c (fun _ => j) x = c (fun _ => i) x := by
        have hh := hc ![i,j] x (Set.mem_iInter.mpr (by
          intro k
          fin_cases k
          · exact hi
          · exact hj))
        rw [cechDiff, Fin.sum_univ_two] at hh
        have h₀ : ![i,j] ∘ (0 : Fin 2).succAbove = fun _ => j := by
          funext k; fin_cases k; rfl
        have h₁ : ![i,j] ∘ (1 : Fin 2).succAbove = fun _ => i := by
          funext k; fin_cases k; rfl
        rw [h₀, h₁] at hh
        apply sub_eq_zero.mp
        simpa [sub_eq_add_neg] using hh
      have glue (i : I) (x : M) (hi : x ∈ U i) :
          cechGlue ρ c x = c (fun _ => i) x := by
        calc
          _ = (ρ x).sum (fun _ r => r) • c (fun _ => i) x := by
            unfold cechGlue Finsupp.sum
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j hj =>
              congrArg ((ρ x j) • ·) (pair i j x hi (hρ.1 x j (Finsupp.mem_support_iff.mp hj)))
          _ = _ := by rw [hρ.2, one_smul]
      refine ⟨glue, ?_⟩
      intro g hg
      funext x
      calc
        _ = (ρ x).sum (fun _ r => r) • g x := by rw [hρ.2, one_smul]
        _ = _ := by
          unfold cechGlue Finsupp.sum
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j hj =>
            congrArg ((ρ x j) • ·) (hg j x (hρ.1 x j (Finsupp.mem_support_iff.mp hj)))
    · intro p c
      constructor
      · intro ha
        constructor
        · intro σ i j hij he x
          unfold cechHomotopy Finsupp.sum
          apply Finset.sum_eq_zero
          intro a _
          dsimp only
          rw [ha.1 (Fin.cons a σ) i.succ j.succ (by simpa using hij) (by simpa using he), smul_zero]
        · intro σ i x
          unfold cechHomotopy Finsupp.sum
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          have he : Fin.cons a (σ ∘ Equiv.swap i.castSucc i.succ) =
              (Fin.cons a σ : Fin (p+2) → I) ∘
                Equiv.swap i.succ.castSucc i.succ.succ := by
            funext k
            cases k using Fin.cases with
            | zero => simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero i.castSucc),
                Ne.symm (Fin.succ_ne_zero i.succ)]
            | succ k =>
              by_cases h : k = i.castSucc
              · subst k; simp
              by_cases g : k = i.succ
              · subst k; simp
              simp [Equiv.swap_apply_def, h, g]
          dsimp only
          rw [he, ha.2, smul_neg]
      · intro hc σ x hx
        have aux (a : I) (ha : a ∈ (ρ x).support) :
            (∑ j : Fin (p+2), (-1 : ℤ)^j.val • c (Fin.cons a (σ ∘ j.succAbove)) x) =
              c σ x := by
          have hh := hc (Fin.cons a σ) x (Set.mem_iInter.mpr (by
            intro k
            cases k using Fin.cases with
            | zero => simpa using hρ.1 x a (Finsupp.mem_support_iff.mp ha)
            | succ k => simpa using Set.mem_iInter.mp hx k))
          rw [cechDiff, Fin.sum_univ_succ] at hh
          have h0 : (Fin.cons a σ : Fin (p+3) → I) ∘ Fin.succ = σ := by
            funext k; simp
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, h0,
            Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_comp_succ_succAbove,
            Finset.sum_neg_distrib] at hh
          symm
          apply sub_eq_zero.mp
          rw [sub_eq_add_neg]
          exact hh
        unfold cechDiff cechHomotopy Finsupp.sum
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        calc
          _ = ∑ a ∈ (ρ x).support, ρ x a • c σ x := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← aux a ha, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
          _ = _ := by rw [← Finset.sum_smul]; exact (congrArg (· • c σ x) (hρ.2 x)).trans (one_smul R _)
  · intro M I _ _ U P h
    obtain ⟨J,hJ,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable U h.1.1
    refine ⟨J, hJ, ⟨fun j => h.1.1 j.val, ?_⟩, ?_⟩
    · rw [← h.1.2, ← hcov]
      ext x
      simp
    · intro s hs
      have he : (⋂ j ∈ s, U (j : J).val) = ⋂ i ∈ s.image Subtype.val, U i := by
        ext x
        simp only [Set.mem_iInter, Finset.mem_image]
        exact ⟨fun f _ ⟨j,hj,e⟩ => e ▸ f j hj, fun f j hj => f _ ⟨j,hj,rfl⟩⟩
      rw [he]
      exact h.2 _ (hs.image _)
  · intro M I R V _ _ _ U J ρ ρJ hρ hJ c hc
    have pair (i j : I) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
        c (fun _ => j) x = c (fun _ => i) x := by
      have hh := hc ![i,j] x (Set.mem_iInter.mpr (by
        intro k
        fin_cases k
        · exact hi
        · exact hj))
      rw [cechDiff, Fin.sum_univ_two] at hh
      have h₀ : ![i,j] ∘ (0 : Fin 2).succAbove = fun _ => j := by
        funext k; fin_cases k; rfl
      have h₁ : ![i,j] ∘ (1 : Fin 2).succAbove = fun _ => i := by
        funext k; fin_cases k; rfl
      rw [h₀, h₁] at hh
      apply sub_eq_zero.mp
      simpa [sub_eq_add_neg] using hh
    have glue (i : I) (x : M) (hi : x ∈ U i) :
        cechGlue ρ c x = c (fun _ => i) x := by
      calc
        _ = (ρ x).sum (fun _ r => r) • c (fun _ => i) x := by
          unfold cechGlue Finsupp.sum
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j hj =>
            congrArg ((ρ x j) • ·) (pair i j x hi (hρ.1 x j (Finsupp.mem_support_iff.mp hj)))
        _ = _ := by rw [hρ.2, one_smul]
    funext x
    calc
      _ = (ρJ x).sum (fun _ r => r) • cechGlue ρ c x := by
        unfold cechGlue Finsupp.sum
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj =>
          congrArg ((ρJ x j) • ·) (glue j.val x (hJ.1 x j (Finsupp.mem_support_iff.mp hj))).symm
      _ = _ := by rw [hJ.2, one_smul]
