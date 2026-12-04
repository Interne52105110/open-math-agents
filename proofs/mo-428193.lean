import OMAStatements.S_mo_428193
import Mathlib

/-!
Both definitions are equivalent to semisimplicity of the `ℂ[G]`-module `ρ.asModule`.
Invariant subspaces of `V` correspond to `ℂ[G]`-submodules of `ρ.asModule` through an
order embedding `down` (via `Subrepresentation.ofSubmodule'`) whose image is exactly the set of
invariant subspaces; it preserves `⊥`, `⊤`, `⊓`, `⊔` and complements. A direct sum of
irreducibles gives `sSup` of simple submodules `= ⊤`, hence semisimplicity, hence complements;
conversely complements give semisimplicity, hence an independent family of simple submodules
with supremum `⊤`, which is transported back to an internal direct sum of irreducibles.
-/

open OMA.S_mo_428193 in
theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  intro G V _ _ _ ρ
  unfold Def1 Def2 IsIrreducibleSub
  obtain ⟨down, hmem, hinv, hsurj⟩ : ∃ down : Submodule (MonoidAlgebra ℂ G) ρ.asModule →
      Submodule ℂ V, (∀ N x, x ∈ down N ↔ ρ.asModuleEquiv.symm x ∈ N) ∧
      (∀ N, IsInvariant ρ (down N)) ∧ (∀ W, IsInvariant ρ W → ∃ N, down N = W) :=
    ⟨fun N => (Subrepresentation.ofSubmodule' N).toSubmodule, fun _ _ => Iff.rfl,
      fun N g _ hw => (Subrepresentation.ofSubmodule' N).apply_mem_toSubmodule g hw,
      fun W hW => ⟨Subrepresentation.asSubmodule ⟨W, fun g _ hv => hW g _ hv⟩,
        Submodule.ext fun _ => Iff.rfl⟩⟩
  have hle : ∀ N N', down N ≤ down N' ↔ N ≤ N' := by
    intro N N'
    constructor
    · intro h y hy
      have h1 := h ((hmem N (ρ.asModuleEquiv y)).2
        (by rw [LinearEquiv.symm_apply_apply]; exact hy))
      rw [hmem, LinearEquiv.symm_apply_apply] at h1
      exact h1
    · intro h x hx
      rw [hmem] at hx ⊢
      exact h hx
  have hbot : down ⊥ = ⊥ := Submodule.ext fun x => by simp [hmem]
  have htop : down ⊤ = ⊤ := Submodule.ext fun x => by simp [hmem]
  have hinf : ∀ N N', down (N ⊓ N') = down N ⊓ down N' := fun N N' =>
    Submodule.ext fun x => by simp only [hmem, Submodule.mem_inf]
  have hinj : ∀ N N', down N = down N' → N = N' := fun N N' h =>
    le_antisymm ((hle N N').1 h.le) ((hle N' N).1 h.ge)
  have hsupinv : ∀ A B, IsInvariant ρ A → IsInvariant ρ B → IsInvariant ρ (A ⊔ B) := by
    intro A B hA hB g w hw
    have key : A ⊔ B ≤ (A ⊔ B).comap (ρ g) :=
      sup_le (fun x hx => Submodule.mem_comap.2 (Submodule.mem_sup_left (hA g x hx)))
        (fun x hx => Submodule.mem_comap.2 (Submodule.mem_sup_right (hB g x hx)))
    exact key hw
  have hsup : ∀ N N', down (N ⊔ N') = down N ⊔ down N' := by
    intro N N'
    obtain ⟨P, hP⟩ := hsurj _ (hsupinv _ _ (hinv N) (hinv N'))
    apply le_antisymm
    · rw [← hP, hle]
      exact sup_le ((hle _ _).1 (by rw [hP]; exact le_sup_left))
        ((hle _ _).1 (by rw [hP]; exact le_sup_right))
    · exact sup_le ((hle _ _).2 le_sup_left) ((hle _ _).2 le_sup_right)
  have hcompl : ∀ N N', IsCompl N N' ↔ IsCompl (down N) (down N') := by
    intro N N'
    rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
      ← hinf, ← hsup, ← hbot, ← htop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], by rw [h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hinj _ _ h1, hinj _ _ h2⟩
  constructor
  · rintro ⟨ι, _, W, hW, hint⟩ U hU
    have hatom : ∀ i, ∃ N, down N = W i ∧ IsSimpleModule (MonoidAlgebra ℂ G) N := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hW i
      obtain ⟨N, hN⟩ := hsurj _ h1
      refine ⟨N, hN, isSimpleModule_iff_isAtom.2 ⟨?_, ?_⟩⟩
      · rintro rfl
        exact h2 (by rw [← hN, hbot])
      · intro b hb
        rcases h3 (down b) (hinv b) (by rw [← hN]; exact (hle _ _).2 hb.le) with h | h
        · exact hinj _ _ (h.trans hbot.symm)
        · exact absurd (hinj _ _ (h.trans hN.symm)) hb.ne
    choose N hN hNs using hatom
    have hss : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
      apply IsSemisimpleModule.of_sSup_simples_eq_top
      apply hinj
      rw [htop, eq_top_iff, ← hint.submodule_iSup_eq_top]
      exact iSup_le fun i => by
        rw [← hN i]
        exact (hle _ _).2 (le_sSup (show N i ∈ {m : Submodule (MonoidAlgebra ℂ G) ρ.asModule |
          IsSimpleModule (MonoidAlgebra ℂ G) m} from hNs i))
    obtain ⟨P, hP⟩ := hsurj U hU
    obtain ⟨Q, hQ⟩ := exists_isCompl P
    exact ⟨down Q, hinv Q, by rw [← hP]; exact (hcompl P Q).1 hQ⟩
  · intro h2
    have hss : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
      rw [isSemisimpleModule_iff]
      refine ⟨fun N => ?_⟩
      obtain ⟨U', hU', hc⟩ := h2 (down N) (hinv N)
      obtain ⟨Q, hQ⟩ := hsurj U' hU'
      exact ⟨Q, (hcompl N Q).2 (by rw [hQ]; exact hc)⟩
    obtain ⟨s, hind, hsup_s, hsimple⟩ :=
      IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule
    refine ⟨s, inferInstance, fun i => down i.1, fun i => ?_, ?_⟩
    · have hat := isSimpleModule_iff_isAtom.1 (hsimple i.1 i.2)
      refine ⟨hinv _, fun h => hat.1 (hinj _ _ (h.trans hbot.symm)), fun U hU hle' => ?_⟩
      obtain ⟨P, rfl⟩ := hsurj U hU
      rcases ((hle _ _).1 hle').lt_or_eq with hlt | heq
      · exact Or.inl (by rw [hat.2 P hlt, hbot])
      · exact Or.inr (by rw [heq])
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨?_, ?_⟩
      · have hind' := (sSupIndep_iff s).1 hind
        rw [iSupIndep_def] at hind' ⊢
        intro i
        have hd := hind' i
        rw [disjoint_iff] at hd ⊢
        apply le_antisymm _ bot_le
        calc down i.1 ⊓ ⨆ j, ⨆ (_ : j ≠ i), down j.1
            ≤ down i.1 ⊓ down (⨆ j, ⨆ (_ : j ≠ i), j.1) :=
              inf_le_inf_left _ (iSup₂_le fun j hj =>
                (hle _ _).2 (le_iSup₂ (f := fun (j : s) (_ : j ≠ i) => j.1) j hj))
          _ = ⊥ := by rw [← hinf, hd, hbot]
      · have hinvS : IsInvariant ρ (⨆ i : s, down i.1) := by
          intro g w hw
          have key : (⨆ i : s, down i.1) ≤ (⨆ i : s, down i.1).comap (ρ g) :=
            iSup_le fun i x hx =>
              Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i (hinv i.1 g x hx))
          exact key hw
        obtain ⟨P, hP⟩ := hsurj _ hinvS
        apply le_antisymm le_top
        rw [← hP, ← htop, hle, ← hsup_s]
        exact sSup_le fun m hm => (hle _ _).1 (by
          rw [hP]
          exact le_iSup (fun i : s => down i.1) ⟨m, hm⟩)
