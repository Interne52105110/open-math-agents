import OMAStatements.S_mo_266558
import Mathlib

/-!
Testing on quotients counts maps killing prescribed elements. Inclusion-exclusion
then isolates injective endomorphisms. Independence of characters recovers the
multiplicity of the identity pullback of the second character.
-/

open CategoryTheory OMA.S_mo_266558 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266558.main) := by
  classical
  rintro ⟨G, instG, finG, w, u, hd, he⟩
  let _ := Fintype.ofFinite G
  let _ := homFintype G G
  let D (x : H4 G) (f : G →* G) : ℂ :=
    (w (.ofAdd (hmap f x)) : ℂ) - (u (.ofAdd (hmap f x)) : ℂ)
  let maps (S : Set G) (T : Finset G) :=
    Finset.univ.filter fun f : G →* G => (∀ a ∈ S, f a = 1) ∧ ∀ b ∈ T, f b ≠ 1
  have mem (S : Set G) (T : Finset G) (f : G →* G) :
      f ∈ maps S T ↔ (∀ a ∈ S, f a = 1) ∧ ∀ b ∈ T, f b ≠ 1 := by
    simp [maps]
  have vanish (x : H4 G) (T : Finset G) (S : Set G) :
      ∑ f ∈ maps S T, D x f = 0 := by
    induction T using Finset.induction_on generalizing S with
    | empty =>
      let N := Subgroup.normalClosure S
      let q := QuotientGroup.mk' N
      let _ := homFintype (G ⧸ N) G
      have hh := he (G ⧸ N) inferInstance inferInstance (hmap q x)
      unfold stateSum at hh
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hh
      refine Eq.trans ?_ hh
      symm
      refine Finset.sum_bij (fun f _ => f.comp q) ?_ ?_ ?_ ?_
      · intro f _
        refine (mem S ∅ _).mpr ⟨?_, by simp⟩
        intro a ha
        have hq : a ∈ q.ker := by
          unfold q
          rw [QuotientGroup.ker_mk']
          exact Subgroup.subset_normalClosure ha
        exact (congrArg f (show q a = 1 from hq)).trans (map_one f)
      · intro f _ g _ h
        apply DFunLike.ext
        intro y
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N y
        exact DFunLike.congr_fun h a
      · intro f hf
        have hk : N ≤ f.ker :=
          Subgroup.normalClosure_le_normal (fun a ha => ((mem S ∅ f).mp hf).1 a ha)
        exact ⟨QuotientGroup.lift N f hk, Finset.mem_univ _, QuotientGroup.lift_comp_mk' N f hk⟩
      · intro f _
        have hc : hmap (f.comp q) = hmap q ≫ hmap f :=
          groupHomology.map_comp (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ (G ⧸ N) ℤ)
            (C := Rep.trivial ℤ G ℤ) q f (𝟙 _) (𝟙 _) 4
        unfold D
        rw [hc]
        rfl
    | @insert a T _ ih =>
      have hp := Finset.sum_filter_add_sum_filter_not (maps S T) (fun f => f a = 1) (D x)
      have h₁ : (maps S T).filter (fun f => f a = 1) = maps (insert a S) T := by
        ext f
        simp only [maps, Finset.mem_filter, Finset.mem_univ, true_and, Set.forall_mem_insert]
        tauto
      have h₂ : (maps S T).filter (fun f => ¬ f a = 1) = maps S (insert a T) := by
        ext f
        simp only [maps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
        tauto
      rw [h₁, h₂, ih (insert a S), ih S, zero_add] at hp
      exact hp
  let A := maps ∅ (Finset.univ.erase 1)
  let χ (v : Character G) (f : G →* G) : Multiplicative (H4 G) →* ℂ :=
    { toFun := fun x => (v (.ofAdd (hmap f x.toAdd)) : ℂ)
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have eq : ∑ f ∈ A, Finsupp.single (χ w f) (1 : ℂ) =
      ∑ f ∈ A, Finsupp.single (χ u f) (1 : ℂ) := by
    apply (linearIndependent_monoidHom (Multiplicative (H4 G)) ℂ).finsuppLinearCombination_injective
    simp only [map_sum, Finsupp.linearCombination_single, one_smul]
    funext x
    simp only [Finset.sum_apply]
    have hz := vanish x.toAdd (Finset.univ.erase 1) ∅
    unfold D at hz
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hz
    exact hz
  let c := χ u (MonoidHom.id G)
  have no (f : G →* G) (hf : f ∈ A) : χ w f ≠ c := by
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_one f).mpr
      intro a ha
      by_contra hn
      exact ((mem ∅ (Finset.univ.erase 1) f).mp hf).2 a (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩) ha
    intro h
    obtain ⟨x, hx⟩ := hd (MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hi))
    have hh := DFunLike.congr_fun h (.ofAdd x)
    change (w (.ofAdd (hmap f x)) : ℂ) = (u (.ofAdd (hmap (MonoidHom.id G) x)) : ℂ) at hh
    have hid : hmap (MonoidHom.id G) = 𝟙 (H4 G) := groupHomology.map_id (A := Rep.trivial ℤ G ℤ) 4
    rw [hid] at hh
    exact hx (Subtype.ext hh)
  have count := DFunLike.congr_fun eq c
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at count
  rw [Finset.sum_eq_zero (fun f hf => if_neg (no f hf)), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one] at count
  have hm : MonoidHom.id G ∈ A := by
    simp [A, maps]
  have pos : 0 < (A.filter fun f => χ u f = c).card :=
    Finset.card_pos.mpr ⟨MonoidHom.id G, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  exact (Nat.cast_ne_zero.mpr pos.ne' : ((A.filter fun f => χ u f = c).card : ℂ) ≠ 0) count.symm
