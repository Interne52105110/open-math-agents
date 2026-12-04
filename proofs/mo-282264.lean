import OMAStatements.S_mo_282264
import Mathlib

/-!
A class that is transitive and closed under pairing contains `A` and `R` exactly when it contains
the pair `{A, R}`; this gives the first two parts. For the third, `A ⊆ R` gives `A ∪ R = R`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282264.main := by
  intro inner hin A R
  have hA : A ∈ ({A, R} : ZFSet) := ZFSet.mem_pair.2 (Or.inl rfl)
  have hR : R ∈ ({A, R} : ZFSet) := ZFSet.mem_pair.2 (Or.inr rfl)
  refine ⟨fun M => ⟨fun h => ⟨h.1, (hin M h.1).2 h.2.1 h.2.2⟩,
      fun h => ⟨h.1, (hin M h.1).1 hA h.2, (hin M h.1).1 hR h.2⟩⟩,
    fun L => ⟨fun h => ⟨h.1, (hin L h.1).2 h.2.1 h.2.2.1,
        fun M hM hp x hx => h.2.2.2 M hM ((hin M hM).1 hA hp) ((hin M hM).1 hR hp) x hx⟩,
      fun h => ⟨h.1, (hin L h.1).1 hA h.2.1, (hin L h.1).1 hR h.2.1,
        fun M hM ha hr x hx => h.2.2 M hM ((hin M hM).2 ha hr) x hx⟩⟩,
    fun hAR M => ?_⟩
  have hU : A ∪ R = R :=
    ZFSet.ext fun z => by
      rw [ZFSet.mem_union]
      exact ⟨fun h => h.elim (fun h => ZFSet.subset_def.1 hAR h) id, Or.inr⟩
  rw [hU]
