import OMAStatements.S_mo_486397
import Mathlib

/-!
The lower central series commutes with the quotient map.
Its nth term maps to the trivial subgroup by construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_486397.main := by
  intro G _ n
  let N := (⊤ : Subgroup G).lowerCentralSeries n
  refine ⟨inferInstance, Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ n), rfl, ?_⟩
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨n, ?_⟩
  have h : N.map (QuotientGroup.mk' N) = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (by rw [QuotientGroup.ker_mk'])
  unfold N at h
  rw [Subgroup.map_lowerCentralSeries, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)] at h
  exact h
