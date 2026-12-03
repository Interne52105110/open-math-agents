import OMAStatements.S_mo_330447
import Mathlib

/-!
Part 1: for a good preradical, the fixed modules are closed under quotients (image of the top
submodule), direct sums (the summand inclusions span), and every nonzero module contains the
nonzero fixed submodule `τ M`; the trace of the fixed class is `τ` by functoriality and
idempotence. Part 2: for a closed class, the trace is the image of the direct sum of the class
members inside `M`, so it is in the class; functoriality, idempotence and nonvanishing follow.
-/

open scoped DirectSum in
theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  intro R _
  classical
  constructor
  · intro τ hτ
    obtain ⟨G1, G2, G3⟩ := hτ
    have hC : OMA.S_mo_330447.ClosedClass (OMA.S_mo_330447.Fixed τ) := by
      refine ⟨?_, ?_, ?_⟩
      · intro M N f hf hM
        unfold OMA.S_mo_330447.Fixed at hM ⊢
        have h1 := G1 f
        rw [hM, Submodule.map_top, LinearMap.range_eq_top.mpr hf] at h1
        exact eq_top_iff.mpr h1
      · intro ι V hV
        unfold OMA.S_mo_330447.Fixed at hV ⊢
        rw [eq_top_iff]
        have htop : (⊤ : Submodule R (⨁ i, (V i : Type))) ≤
            ⨆ i, LinearMap.range (DirectSum.lof R ι (fun i => (V i : Type)) i) :=
          (DFinsupp.iSup_range_lsingle).ge
        refine le_trans htop (iSup_le fun i => ?_)
        have h1 := G1 (M := V i) (N := ModuleCat.of R (⨁ i, (V i : Type)))
          (DirectSum.lof R ι (fun i => (V i : Type)) i)
        rw [hV i, Submodule.map_top] at h1
        exact h1
      · intro M hM
        exact ⟨τ M, G3 M hM, G2 M⟩
    refine ⟨hC, ?_⟩
    funext M
    unfold OMA.S_mo_330447.Trace
    apply le_antisymm
    · refine iSup_le fun S => ?_
      have h1 := G1 (M := ModuleCat.of R S.val) (N := M) S.val.subtype
      have h2 : τ (ModuleCat.of R S.val) = ⊤ := S.property
      rw [h2] at h1
      exact le_trans (Submodule.map_subtype_top S.val).ge h1
    · exact le_iSup_of_le (f := fun S : {S : Submodule R M //
        OMA.S_mo_330447.Fixed τ (ModuleCat.of R S)} => S.val) ⟨τ M, G2 M⟩ le_rfl
  · intro P hP
    obtain ⟨C1, C2, C3⟩ := hP
    have hTop : ∀ N : ModuleCat R, P N ↔ P (ModuleCat.of R (⊤ : Submodule R N)) := by
      intro N
      constructor
      · intro h
        exact C1 (M := N) (N := ModuleCat.of R (⊤ : Submodule R N))
          (Submodule.topEquiv (R := R) (M := N)).symm.toLinearMap
          (Submodule.topEquiv (R := R) (M := N)).symm.surjective h
      · intro h
        exact C1 (M := ModuleCat.of R (⊤ : Submodule R N)) (N := N)
          (Submodule.topEquiv (R := R) (M := N)).toLinearMap
          (Submodule.topEquiv (R := R) (M := N)).surjective h
    have hT : ∀ M : ModuleCat R, P (ModuleCat.of R (OMA.S_mo_330447.Trace P M)) := by
      intro M
      let ι := {S : Submodule R M // P (ModuleCat.of R S)}
      have hsum := C2 (ι := ι) (fun S => ModuleCat.of R S.val) (fun S => S.property)
      let g : (Π₀ S : ι, (S.val : Type)) →ₗ[R] M := DFinsupp.lsum ℕ (fun S : ι => S.val.subtype)
      have hR : P (ModuleCat.of R (LinearMap.range g)) :=
        C1 (M := ModuleCat.of R (⨁ S : ι, (ModuleCat.of R S.val : Type)))
          (N := ModuleCat.of R (LinearMap.range g)) g.rangeRestrict
          (LinearMap.surjective_rangeRestrict (f := g)) hsum
      have heq : OMA.S_mo_330447.Trace P M = LinearMap.range g :=
        Submodule.iSup_eq_range_dfinsupp_lsum (fun S : ι => S.val)
      rw [heq]
      exact hR
    have G1 : ∀ {M N : ModuleCat R} (f : M →ₗ[R] N),
        Submodule.map f (OMA.S_mo_330447.Trace P M) ≤ OMA.S_mo_330447.Trace P N := by
      intro M N f
      unfold OMA.S_mo_330447.Trace
      rw [Submodule.map_iSup]
      refine iSup_le fun S => ?_
      have hS : P (ModuleCat.of R (S.val.map f)) :=
        C1 (M := ModuleCat.of R S.val) (N := ModuleCat.of R (S.val.map f))
          (f.submoduleMap S.val) (LinearMap.submoduleMap_surjective f S.val) S.property
      exact le_iSup_of_le (f := fun T : {T : Submodule R N // P (ModuleCat.of R T)} => T.val)
        ⟨S.val.map f, hS⟩ le_rfl
    have G2 : ∀ M, OMA.S_mo_330447.Trace P
        (ModuleCat.of R (OMA.S_mo_330447.Trace P M)) = ⊤ := by
      intro M
      rw [eq_top_iff]
      have h := (hTop (ModuleCat.of R (OMA.S_mo_330447.Trace P M))).mp (hT M)
      exact le_iSup_of_le (f := fun T : {T : Submodule R
        (ModuleCat.of R (OMA.S_mo_330447.Trace P M)) // P (ModuleCat.of R T)} => T.val)
        ⟨⊤, h⟩ le_rfl
    have G3 : ∀ M : ModuleCat R, Nontrivial M → OMA.S_mo_330447.Trace P M ≠ ⊥ := by
      intro M hM hbot
      obtain ⟨S, hS0, hS⟩ := C3 M hM
      have hle : S ≤ OMA.S_mo_330447.Trace P M :=
        le_iSup_of_le (f := fun T : {T : Submodule R M // P (ModuleCat.of R T)} => T.val)
          ⟨S, hS⟩ le_rfl
      rw [hbot, le_bot_iff] at hle
      exact hS0 hle
    refine ⟨⟨G1, G2, G3⟩, ?_⟩
    funext M
    apply propext
    unfold OMA.S_mo_330447.Fixed
    constructor
    · intro h
      have h1 := hT M
      rw [h] at h1
      exact (hTop M).mpr h1
    · intro h
      rw [eq_top_iff]
      exact le_iSup_of_le (f := fun T : {T : Submodule R M // P (ModuleCat.of R T)} => T.val)
        ⟨⊤, (hTop M).mp h⟩ le_rfl
