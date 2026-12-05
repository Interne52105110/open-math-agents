import OMAStatements.S_mo_405127
import Mathlib

/-!
Transfer to the `k[G]`-module `ρ.asModule`: invariant subspaces correspond to `k[G]`-submodules
(same vectors), irreducible subrepresentations to simple submodules. Then (1) says the simple
submodules span, i.e. the module is semisimple, and (2) says the submodule lattice is
complemented; Mathlib proves these equivalent and provides an independent family of simple
submodules spanning a semisimple module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405127.main := by
  intro k G V _ _ _ _ ρ
  let N : ∀ W : Submodule k V, OMA.S_mo_405127.IsSubrep ρ W →
      Submodule (MonoidAlgebra k G) ρ.asModule :=
    fun W h => Subrepresentation.asSubmodule ⟨W, fun g v hv => h g v hv⟩
  let S : Submodule (MonoidAlgebra k G) ρ.asModule → Submodule k V :=
    fun P => (Subrepresentation.ofSubmodule' P).toSubmodule
  have hSinv : ∀ P, OMA.S_mo_405127.IsSubrep ρ (S P) := by
    intro P g v hv
    exact (Subrepresentation.ofSubmodule' P).apply_mem_toSubmodule g hv
  have F2 : ∀ (p q : Submodule k V) (P Q : Submodule (MonoidAlgebra k G) ρ.asModule),
      (∀ v : V, v ∈ p ↔ v ∈ P) → (∀ v : V, v ∈ q ↔ v ∈ Q) → (IsCompl p q ↔ IsCompl P Q) := by
    intro p q P Q hp hq
    constructor
    · rintro ⟨hd, hcd⟩
      refine ⟨Submodule.disjoint_def.2 fun x hxP hxQ => ?_,
        codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => ?_)⟩
      · exact Submodule.disjoint_def.1 hd x ((hp x).2 hxP) ((hq x).2 hxQ)
      · have hx : ∀ y : V, y ∈ p ⊔ q := by
          rw [codisjoint_iff.1 hcd]
          exact fun y => Submodule.mem_top
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hx x)
        exact Submodule.mem_sup.2 ⟨y, (hp y).1 hy, z, (hq z).1 hz, hyz⟩
    · rintro ⟨hd, hcd⟩
      refine ⟨Submodule.disjoint_def.2 fun x hxP hxQ => ?_,
        codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => ?_)⟩
      · exact Submodule.disjoint_def.1 hd x ((hp x).1 hxP) ((hq x).1 hxQ)
      · have hx : ∀ y : ρ.asModule, y ∈ P ⊔ Q := by
          rw [codisjoint_iff.1 hcd]
          exact fun y => Submodule.mem_top
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hx x)
        exact Submodule.mem_sup.2 ⟨y, (hp y).2 hy, z, (hq z).2 hz, hyz⟩
  constructor
  · rintro ⟨ι, W, hirr, -, hsup⟩ W0 hW0
    have hsimple : ∀ i, IsSimpleModule (MonoidAlgebra k G) (N (W i) (hirr i).1) := by
      intro i
      rw [isSimpleModule_iff_isAtom]
      constructor
      · intro h0
        exact (hirr i).2.1 ((Submodule.eq_bot_iff _).2 fun v hv =>
          (Submodule.eq_bot_iff _).1 h0 v hv)
      · intro P hlt
        rcases (hirr i).2.2 (S P) (hSinv P) (fun v hv => hlt.le hv) with h0 | h0
        · exact (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 h0 v hv
        · exfalso
          apply hlt.ne
          apply le_antisymm hlt.le
          intro v hv
          have hv' : v ∈ S P := by
            rw [h0]
            exact hv
          exact hv'
    have hsemi : IsSemisimpleModule (MonoidAlgebra k G) ρ.asModule := by
      apply IsSemisimpleModule.of_sSup_simples_eq_top
      rw [eq_top_iff]
      intro v _
      have hv : ∀ y : V, y ∈ ⨆ i, W i := by
        rw [hsup]
        exact fun y => Submodule.mem_top
      exact Submodule.iSup_induction W
        (motive := fun x : V => @id ρ.asModule x ∈ sSup {m : Submodule (MonoidAlgebra k G) ρ.asModule |
          IsSimpleModule (MonoidAlgebra k G) m}) (hv v)
        (fun i x hx => (le_sSup (show N (W i) (hirr i).1 ∈ {m : Submodule (MonoidAlgebra k G)
          ρ.asModule | IsSimpleModule (MonoidAlgebra k G) m} from hsimple i)) hx)
        (zero_mem _) (fun _ _ => add_mem)
    obtain ⟨P, hc⟩ := ComplementedLattice.exists_isCompl (N W0 hW0)
    exact ⟨S P, hSinv P, (F2 W0 (S P) (N W0 hW0) P (fun _ => Iff.rfl) (fun _ => Iff.rfl)).2 hc⟩
  · intro h
    have hcl : ComplementedLattice (Submodule (MonoidAlgebra k G) ρ.asModule) := by
      constructor
      intro P
      obtain ⟨W', hW', hc⟩ := h (S P) (hSinv P)
      exact ⟨N W' hW', (F2 _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)).1 hc⟩
    have hsemi : IsSemisimpleModule (MonoidAlgebra k G) ρ.asModule :=
      (isSemisimpleModule_iff _ _).2 hcl
    obtain ⟨s, hind, hsSup, hsimp⟩ :=
      IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra k G) ρ.asModule
    refine ⟨s, fun i => S i.1, fun i => ⟨hSinv _, ?_, ?_⟩, ?_, ?_⟩
    · intro h0
      exact (isSimpleModule_iff_isAtom.1 (hsimp i.1 i.2)).1
        ((Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 h0 v hv)
    · intro U hU hle
      rcases (isSimpleModule_iff_isAtom.1 (hsimp i.1 i.2)).le_iff.1
          (show N U hU ≤ i.1 from fun v hv => hle hv) with h0 | h0
      · left
        exact (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 h0 v hv
      · right
        apply le_antisymm hle
        intro v hv
        have hv' : v ∈ N U hU := by
          rw [h0]
          exact hv
        exact hv'
    · intro i
      rw [Submodule.disjoint_def]
      intro v hv hv'
      apply Submodule.disjoint_def.1 (hind i.2) (@id ρ.asModule v) hv
      exact Submodule.iSup_induction _
        (motive := fun x : V => @id ρ.asModule x ∈ sSup (s \ {i.1})) hv'
        (fun j x hx => Submodule.iSup_induction _
          (motive := fun x : V => @id ρ.asModule x ∈ sSup (s \ {i.1})) hx
          (fun hj y hy => (le_sSup (show j.1 ∈ s \ {i.1} from
            ⟨j.2, fun hji => hj (Subtype.ext hji)⟩)) hy)
          (zero_mem _) (fun _ _ => add_mem))
        (zero_mem _) (fun _ _ => add_mem)
    · rw [Submodule.eq_top_iff']
      intro v
      have hv : ∀ y : ρ.asModule, y ∈ sSup s := by
        rw [hsSup]
        exact fun y => Submodule.mem_top
      have hv' := hv v
      rw [sSup_eq_iSup'] at hv'
      exact Submodule.iSup_induction _ (motive := fun x : ρ.asModule => @id V x ∈ ⨆ i : s, S i.1)
        hv'
        (fun j _ hx => Submodule.mem_iSup_of_mem j hx) (zero_mem _) (fun _ _ => add_mem)
