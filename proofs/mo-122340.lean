import OMAStatements.S_mo_122340
import Mathlib

/-!
A finset of finsets passes `partitionTest` exactly when it is the set of parts of a
finpartition of `univ`: no empty part, and every vertex lies in exactly one part
(which gives pairwise disjointness and covering). Membership in `search` then reduces
to this equivalence, and the emptiness claim follows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_122340.main := by
  intro V _ _ G _
  have PT : ∀ s : Finset (Finset V), OMA.S_mo_122340.partitionTest s ↔
      ∃ P : Finpartition (Finset.univ : Finset V), P.parts = s := by
    intro s
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨s, ?_, ?_, ?_⟩, rfl⟩
      · rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro c hc d hd hcd
        show Disjoint (id c) (id d)
        rw [Finset.disjoint_left]
        intro v hvc hvd
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (h1 v)
        have hc' : c ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hc, hvc⟩
        have hd' : d ∈ s.filter (fun c => v ∈ c) := Finset.mem_filter.mpr ⟨hd, hvd⟩
        rw [he, Finset.mem_singleton] at hc' hd'
        exact hcd (hc'.trans hd'.symm)
      · rw [Finset.eq_univ_iff_forall]
        intro v
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (h1 v)
        have he' : e ∈ s.filter (fun c => v ∈ c) := by
          rw [he]
          exact Finset.mem_singleton_self e
        rw [Finset.mem_filter] at he'
        exact Finset.le_sup (f := id) he'.1 he'.2
      · rw [Finset.bot_eq_empty]
        exact h0
    · rintro ⟨P, rfl⟩
      refine ⟨?_, fun v => ?_⟩
      · rw [← Finset.bot_eq_empty]
        exact P.bot_notMem
      · obtain ⟨t, ⟨ht, hvt⟩, huniq⟩ := P.existsUnique_mem (Finset.mem_univ v)
        rw [Finset.card_eq_one]
        refine ⟨t, ?_⟩
        ext c
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => huniq c h, fun h => h ▸ ⟨ht, hvt⟩⟩
  have S : ∀ s, s ∈ OMA.S_mo_122340.search G ↔
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts = s ∧ OMA.S_mo_122340.acceptable G P.parts := by
    intro s
    unfold OMA.S_mo_122340.search
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, ha⟩
      obtain ⟨P, rfl⟩ := (PT s).mp hp
      exact ⟨P, rfl, ha⟩
    · rintro ⟨P, rfl, ha⟩
      exact ⟨Finset.mem_powerset.mpr fun c _ => Finset.mem_powerset.mpr (Finset.subset_univ c),
        (PT _).mpr ⟨P, rfl⟩, ha⟩
  refine ⟨S, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨P, hP⟩
    exact h P.parts ((S _).mpr ⟨P, rfl, hP⟩)
  · rintro h s hs
    obtain ⟨P, -, hP⟩ := (S s).mp hs
    exact h ⟨P, hP⟩
