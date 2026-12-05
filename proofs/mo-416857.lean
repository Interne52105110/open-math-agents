import OMAStatements.S_mo_416857
import Mathlib

/-!
The map sending `w` to the function `S ↦ ∑ (a meets S), w a` on nonempty `S` is a linear
endomorphism of a finite dimensional space. It is injective: if all these sums vanish, then (using
`S = univ` and `S = Tᶜ`) so does every sum of `w` over the nonempty subsets of a set `T`, and strong
induction on `T` gives `w = 0`. Hence it is surjective, which gives existence (the empty `S` gives
the empty sum, and `H ∅ = 0`), and injectivity gives uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416857.main := by
  intro ι _ _ H hH
  obtain ⟨f, hf⟩ : ∃ f : ({a : Finset ι // a.Nonempty} → ℝ) →ₗ[ℝ]
      ({a : Finset ι // a.Nonempty} → ℝ),
      ∀ w S, f w S = ∑ a with ¬ Disjoint a.val S.val, w a :=
    ⟨{ toFun := fun w S => ∑ a with ¬ Disjoint a.val S.val, w a
       map_add' := fun w v => by
         funext S
         simp [Finset.sum_add_distrib]
       map_smul' := fun c w => by
         funext S
         simp [Finset.mul_sum] }, fun _ _ => rfl⟩
  have hempty : ∀ w : {a : Finset ι // a.Nonempty} → ℝ,
      (∑ a with ¬ Disjoint a.val (∅ : Finset ι), w a) = 0 := by
    intro w
    simp
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun w hw => ?_
    have h : ∀ S : Finset ι, (∑ a with ¬ Disjoint a.val S, w a) = 0 := by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact hempty w
      · have e := congrFun hw ⟨S, hS⟩
        rw [hf] at e
        exact e
    have htot : ∑ a, w a = 0 := by
      have e1 : (Finset.univ.filter fun a : {a : Finset ι // a.Nonempty} =>
          ¬ Disjoint a.val Finset.univ) = Finset.univ :=
        Finset.filter_true_of_mem fun a _ hd => by
          obtain ⟨x, hx⟩ := a.2
          exact Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
      have e := h Finset.univ
      rw [e1] at e
      exact e
    have hsub : ∀ T : Finset ι, (∑ a with a.val ⊆ T, w a) = 0 := by
      intro T
      have e := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : {a : Finset ι // a.Nonempty} => Disjoint a.val Tᶜ) w
      have e2 : (∑ a with a.val ⊆ T, w a) = ∑ a with Disjoint a.val Tᶜ, w a := by
        refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
        exact disjoint_compl_right_iff.symm
      have e3 := h Tᶜ
      linarith
    have hz : ∀ T : Finset ι, ∀ hT : T.Nonempty, w ⟨T, hT⟩ = 0 := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT
        refine Eq.trans (Eq.symm ?_) (hsub T)
        refine Finset.sum_eq_single_of_mem (⟨T, hT⟩ : {a : Finset ι // a.Nonempty})
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl T⟩) ?_
        intro b hb hne
        have hb2 : b.val ⊆ T := (Finset.mem_filter.mp hb).2
        have hb3 : b.val ⊂ T :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hb2, fun e => hne (Subtype.ext e)⟩
        exact ih b.val hb3 b.2
    funext a
    exact hz a.val a.2
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨w, hw⟩ := hsurj (fun S => H S.val)
  refine ⟨w, ?_, ?_⟩
  · intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hempty w, hH]
    · have e := congrFun hw ⟨S, hS⟩
      rw [hf] at e
      exact e
  · intro v hv
    apply hinj
    rw [hw]
    funext S
    rw [hf]
    exact hv S.val
