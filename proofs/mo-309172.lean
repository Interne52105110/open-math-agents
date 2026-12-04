import OMAStatements.S_mo_309172
import Mathlib

/-!
Everything is an unfolding of the definitions. The transpose swaps the two arguments, so it is an
involution and commutes with the disjoint union. A cut exists exactly when no vertex of the second
part meets an edge of the first part, and this condition for the transpose is the same condition
with the quantifiers exchanged. An edge lies outside `inside R A` exactly when it meets a vertex
outside `A`, which gives the last four clauses.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309172.main := by
  have hcut : ∀ (V E : Type) (R : OMA.S_mo_309172.Inc V E) (A B : Set V) (C D : Set E),
      OMA.S_mo_309172.NoCross R B C →
      OMA.S_mo_309172.cut R A B C D =
        some (OMA.S_mo_309172.part R A C, OMA.S_mo_309172.part R B D) := by
    intro V E R A B C D h
    unfold OMA.S_mo_309172.cut
    exact if_pos h
  have hcut' : ∀ (V E : Type) (R : OMA.S_mo_309172.Inc V E) (A B : Set V) (C D : Set E),
      ¬ OMA.S_mo_309172.NoCross R B C → OMA.S_mo_309172.cut R A B C D = none := by
    intro V E R A B C D h
    unfold OMA.S_mo_309172.cut
    exact if_neg h
  refine ⟨fun V E R => rfl, ?_, ?_, ?_, ?_⟩
  · intro V E W F R Q
    funext e v
    cases e <;> cases v <;> rfl
  · intro V E R A B C D
    by_cases h : OMA.S_mo_309172.NoCross R B C
    · have h' : OMA.S_mo_309172.NoCross (OMA.S_mo_309172.tr R) C B :=
        fun e he v hv => h v hv e he
      rw [hcut V E R A B C D h]
      exact hcut E V (OMA.S_mo_309172.tr R) D C B A h'
    · have h' : ¬ OMA.S_mo_309172.NoCross (OMA.S_mo_309172.tr R) C B :=
        fun h2 => h (fun v hv e he => h2 e he v hv)
      rw [hcut' V E R A B C D h]
      exact hcut' E V (OMA.S_mo_309172.tr R) D C B A h'
  · intro V E R A C
    constructor
    · intro h e he v hv
      by_contra hvA
      exact h v hvA e he hv
    · intro h v hv e he hR
      exact hv (h he v hR)
  · intro V E R A C
    have hNC : OMA.S_mo_309172.NoCross R Aᶜ C := fun v hv e he hR => hv (he v hR)
    refine ⟨hcut V E R A Aᶜ C Cᶜ hNC, ?_, ?_, ?_⟩
    · ext e
      constructor
      · intro he
        by_contra hne
        refine he ?_
        intro v hR
        by_contra hvA
        exact hne ⟨v, hvA, hR⟩
      · rintro ⟨v, hvA, hR⟩ he
        exact hvA (he v hR)
    · intro D
      constructor
      · rintro h e ⟨v, hvA, hR⟩
        by_contra heD
        exact h e heD v hvA hR
      · intro h e heD v hvA hR
        exact heD (h ⟨v, hvA, hR⟩)
    · have h' : OMA.S_mo_309172.NoCross (OMA.S_mo_309172.tr R) C Aᶜ :=
        fun e he v hv hR => hv (he v hR)
      exact hcut E V (OMA.S_mo_309172.tr R) Cᶜ C Aᶜ A h'
