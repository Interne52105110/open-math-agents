import OMAStatements.S_mo_161038
import Mathlib

/-!
By linearity it suffices to check `I (I σ) = σ` on a basis vector `σ`. The coefficient of a face
`ρ` in `I (I σ)` is the sum over faces `τ` with `ρ ⊆ τ ⊆ σ` of `(-1)^(|τ|-1) (-1)^(|ρ|-1)`,
which equals `(-1)^|τ \ ρ|`. Every such `τ` is a face, so via `τ ↦ τ \ ρ` this is the
alternating sum over the subsets of `σ \ ρ`, which is `1` if `ρ = σ` and `0` otherwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  intro V K x
  classical
  have hne : ∀ {s : Finset V}, s ∈ K.faces → s.Nonempty := fun hs => (K.isRelLowerSet_faces hs).1
  have hface : ∀ {s t : Finset V}, s ∈ K.faces → t ⊆ s → t.Nonempty → t ∈ K.faces :=
    fun hs ht htn => (K.isRelLowerSet_faces hs).2 ht htn
  have hv : ∀ τ ρ : K.faces, (OMA.S_mo_161038.I K (Finsupp.single τ 1)) ρ =
      if ρ.1 ⊆ τ.1 then (-1 : ℤ) ^ (ρ.1.card - 1) else 0 := by
    intro τ ρ
    rw [OMA.S_mo_161038.I, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq']
    exact if_congr (by simp only [Finset.mem_subtype, Finset.mem_powerset]) rfl rfl
  have hexp : ∀ σ : K.faces, OMA.S_mo_161038.I K (Finsupp.single σ 1) =
      ∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces),
        (-1 : ℤ) ^ (τ.1.card - 1) • Finsupp.single τ (1 : ℤ) := by
    intro σ
    rw [OMA.S_mo_161038.I, Finsupp.linearCombination_single, one_smul]
    exact Finset.sum_congr rfl (fun τ _ => (Finsupp.smul_single_one _ _).symm)
  have hmain : ∀ σ : K.faces, OMA.S_mo_161038.I K (OMA.S_mo_161038.I K (Finsupp.single σ 1)) =
      Finsupp.single σ 1 := by
    intro σ
    ext ρ
    rw [hexp σ, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hv, mul_ite, mul_zero]
    by_cases hρσ : ρ.1 ⊆ σ.1
    · rw [← Finset.sum_filter]
      refine (Finset.sum_bij' (fun τ _ => τ.1 \ ρ.1)
        (fun (S : Finset V) (hS : S ∈ (σ.1 \ ρ.1).powerset) => ⟨S ∪ ρ.1, hface σ.2
          (Finset.union_subset ((Finset.mem_powerset.1 hS).trans Finset.sdiff_subset) hρσ)
          ((hne ρ.2).mono Finset.subset_union_right)⟩)
        (g := fun S : Finset V => (-1 : ℤ) ^ S.card) ?_ ?_ ?_ ?_ ?_).trans ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hτ ⊢
        exact Finset.sdiff_subset_sdiff hτ.1 (Finset.Subset.refl _)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hS ⊢
        exact ⟨Finset.union_subset (hS.trans Finset.sdiff_subset) hρσ,
          Finset.subset_union_right⟩
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hτ
        exact Subtype.ext (Finset.sdiff_union_of_subset hτ.2)
      · intro S hS
        simp only [Finset.mem_powerset] at hS
        exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hS Finset.sdiff_disjoint)
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hτ
        have h1 := Finset.card_sdiff_add_card_eq_card hτ.2
        obtain ⟨c, hc⟩ : ∃ c, ρ.1.card = c + 1 :=
          ⟨ρ.1.card - 1, by have := (hne ρ.2).card_pos; omega⟩
        rw [← h1, hc, show (τ.1 \ ρ.1).card + (c + 1) - 1 = (τ.1 \ ρ.1).card + c by omega,
          Nat.add_sub_cancel, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨c, rfl⟩, mul_one]
      · rw [Finset.sum_powerset_neg_one_pow_card, Finsupp.single_apply]
        refine if_congr ?_ rfl rfl
        rw [Finset.sdiff_eq_empty_iff_subset, Subtype.ext_iff]
        exact ⟨fun h => Finset.Subset.antisymm h hρσ, fun h => subset_of_eq h⟩
    · rw [Finsupp.single_apply,
        if_neg (fun h => hρσ (subset_of_eq (congrArg Subtype.val h.symm)))]
      exact Finset.sum_eq_zero (fun τ hτ => by
        rw [if_neg (fun hρτ => hρσ (hρτ.trans (Finset.mem_powerset.1 (Finset.mem_subtype.1 hτ))))])
  have hcomp : (OMA.S_mo_161038.I K).comp (OMA.S_mo_161038.I K) = LinearMap.id :=
    Finsupp.lhom_ext (fun σ c => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Finsupp.smul_single_one, map_smul, map_smul,
        hmain])
  exact LinearMap.congr_fun hcomp x
