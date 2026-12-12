import OMAStatements.S_mo_331904
import Mathlib

/-!
Freyd's argument. Suppose `C` has coproducts and `𝟙 X ≠ 0`. Let `K` be the small type of
all morphisms between the objects `r i`. Sending a subset `S` of `K` to the morphism
`∐_K X ⟶ X` which is `𝟙` on the summands in `S` and `0` elsewhere, then through the faithful
functor `F` and the isomorphisms with the `r i`, gives an injection `Set K → K`, contradicting
Cantor. So every object is zero, and conversely a category whose objects are all zero (and
which is nonempty) has all coproducts. The remaining clauses are trivial for zero objects
(every object is the coproduct of the empty family). Finite modules are, up to isomorphism,
quotients of `R^n`, which gives a small family in the module case.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  have key : ∀ (I : Type u_2) (r : I → D), (∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) →
      OMA.S_mo_331904.Classification C := by
    intro I r hr
    have hzero : HasCoproducts.{u_2} C → ∀ X : C, IsZero X := by
      intro hc X
      rw [IsZero.iff_id_eq_zero]
      by_contra hne
      obtain ⟨a0, ⟨ea⟩⟩ := hr (∐ fun _ : (Σ a b : I, (r a ⟶ r b)) => X)
      obtain ⟨b0, ⟨eb⟩⟩ := hr X
      classical
      let φ : Set (Σ a b : I, (r a ⟶ r b)) → ((∐ fun _ : (Σ a b : I, (r a ⟶ r b)) => X) ⟶ X) :=
        fun S => Sigma.desc fun k => if k ∈ S then 𝟙 X else 0
      let Φ : Set (Σ a b : I, (r a ⟶ r b)) → (Σ a b : I, (r a ⟶ r b)) :=
        fun S => ⟨a0, b0, ea.hom ≫ F.map (φ S) ≫ eb.inv⟩
      apply Function.cantor_injective Φ
      intro S T h
      have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
      rw [cancel_epi, cancel_mono] at h2
      have h3 := F.map_injective h2
      ext k
      have h4 := congrArg (fun g => Sigma.ι _ k ≫ g) h3
      simp only [φ, Sigma.ι_desc] at h4
      by_cases hS : k ∈ S <;> by_cases hT : k ∈ T
      · exact iff_of_true hS hT
      · rw [if_pos hS, if_neg hT] at h4
        exact absurd h4 hne
      · rw [if_neg hS, if_pos hT] at h4
        exact absurd h4.symm hne
      · exact iff_of_false hS hT
    have hempty : ∀ Y : C, IsZero Y → ∀ P : Set C,
        (∀ (J : Type u_2) (A : J → C) (s : Cofan A), IsColimit s → (∀ j, A j ∈ P) → s.pt ∈ P) →
        Y ∈ P := by
      intro Y hY P hP
      exact hP {i : I // False} (fun i => i.2.elim) (Cofan.mk Y fun i => i.2.elim)
        (Cofan.IsColimit.mk _ (fun t => hY.to_ t.pt) (fun _ j => j.2.elim)
          (fun _ _ _ => hY.eq_of_src _ _)) (fun i => i.2.elim)
    refine ⟨⟨fun hc => ⟨⟨∐ fun i : {i : I // False} => i.2.elim⟩, hzero hc⟩, ?_⟩, fun hc => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨Z⟩, hall⟩
      intro J
      exact ⟨fun G => HasColimit.mk
        { cocone :=
            { pt := Z
              ι :=
                { app := fun j => (hall _).to_ Z
                  naturality := fun _ _ _ => (hall _).eq_of_src _ _ } }
          isColimit :=
            { desc := fun s => (hall Z).to_ s.pt
              fac := fun _ _ => (hall _).eq_of_src _ _
              uniq := fun _ _ _ => (hall Z).eq_of_src _ _ } }⟩
    · intro X J A s _
      refine ⟨fun p q _ => DFinsupp.ext fun i => (hzero hc X).eq_of_src _ _,
        fun g => ⟨0, (hzero hc X).eq_of_src _ _⟩⟩
    · intro G P _ hP
      exact Set.eq_univ_of_forall fun Y => hempty Y (hzero hc Y) P hP
  refine ⟨key, fun R _ Q hQ => key (Σ n : ℕ, Submodule R (Fin n → R))
    (fun j => Q.obj (ModuleCat.of R ((Fin j.1 → R) ⧸ j.2))) fun X => ?_⟩
  obtain ⟨M, _, ⟨e⟩⟩ := hQ X
  obtain ⟨n, S, ⟨f⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  exact ⟨⟨n, S⟩, ⟨Q.mapIso f.toModuleIso ≪≫ e⟩⟩
