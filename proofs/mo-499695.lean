import OMAStatements.S_mo_499695
import Mathlib

/-!
Baire space has cardinality continuum, so every characteristic of a property failing on the whole
space is attained and at most the continuum. The old assertion holds exactly when the
characteristic equals the continuum, which gives parts 1, 2 and 4. For part 3 take the size
properties: their characteristics are l and k, and the old assertion for the first one is false.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499695.main := by
  have hmk : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  have huniv : Cardinal.mk (Set.univ : Set (ℕ → ℕ)) = Cardinal.continuum := by
    rw [Cardinal.mk_univ, hmk]
  have F2 : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ →
      OMA.S_mo_499695.characteristic P ≤ Cardinal.continuum := fun P hP =>
    csInf_le' ⟨Set.univ, hP, huniv⟩
  have F3 : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ →
      ∃ X₀ : Set (ℕ → ℕ), ¬ P X₀ ∧
        Cardinal.mk X₀ = OMA.S_mo_499695.characteristic P := fun P hP =>
    csInf_mem (s := {k : Cardinal | ∃ X : Set (ℕ → ℕ), ¬ P X ∧ Cardinal.mk X = k})
      ⟨Cardinal.continuum, Set.univ, hP, huniv⟩
  have A : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ →
      (OMA.S_mo_499695.Old P ↔ OMA.S_mo_499695.characteristic P = Cardinal.continuum) := by
    intro P hP
    constructor
    · intro hO
      refine le_antisymm (F2 P hP) ?_
      obtain ⟨X₀, hX₀, hc⟩ := F3 P hP
      rw [← not_lt]
      intro hlt
      exact hX₀ (hO X₀ (hc ▸ hlt))
    · intro h X hX
      by_contra hPX
      have : OMA.S_mo_499695.characteristic P ≤ Cardinal.mk X := csInf_le' ⟨X, hPX, rfl⟩
      rw [h] at this
      exact absurd hX (not_lt.mpr this)
  have A' : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ →
      (¬ OMA.S_mo_499695.Old P ↔ OMA.S_mo_499695.characteristic P < Cardinal.continuum) := by
    intro P hP
    rw [A P hP, lt_iff_le_and_ne]
    exact ⟨fun h => ⟨F2 P hP, h⟩, fun h => h.2⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro P Q hP hQ
    refine ⟨?_, ?_⟩
    · by_cases hO : OMA.S_mo_499695.Old P
      · have h1 := (A P hP).mp hO
        constructor
        · intro h
          exact Or.inr ((A Q hQ).mp (h hO))
        · rintro (h | h)
          · exact absurd h (by rw [h1]; exact lt_irrefl _)
          · exact fun _ => (A Q hQ).mpr h
      · exact ⟨fun _ => Or.inl ((A' P hP).mp hO), fun _ h => absurd h hO⟩
    · intro hle hO
      apply (A Q hQ).mpr
      exact le_antisymm (F2 Q hQ) (((A P hP).mp hO) ▸ hle)
  · intro k l hkl hl
    have hlc : l ≤ Cardinal.mk (ℕ → ℕ) := hmk ▸ hl.le
    have hkc : k ≤ Cardinal.mk (ℕ → ℕ) := hmk ▸ (hkl.trans hl).le
    obtain ⟨Xl, hXl⟩ := Cardinal.le_mk_iff_exists_set.mp hlc
    obtain ⟨Xk, hXk⟩ := Cardinal.le_mk_iff_exists_set.mp hkc
    have hchar : ∀ m : Cardinal, ∀ Y : Set (ℕ → ℕ), Cardinal.mk Y = m →
        OMA.S_mo_499695.characteristic (fun X => Cardinal.mk X < m) = m := by
      intro m Y hY
      have hn : ¬ Cardinal.mk Y < m := by
        rw [hY]
        exact lt_irrefl _
      refine le_antisymm (csInf_le' ⟨Y, hn, hY⟩) ?_
      refine le_csInf ⟨m, Y, hn, hY⟩ ?_
      rintro κ ⟨X, hX, rfl⟩
      exact not_lt.mp hX
    refine ⟨fun X => Cardinal.mk X < l, fun X => Cardinal.mk X < k, fun _ => Iff.rfl,
      fun _ => Iff.rfl, ?_, ?_, hchar l Xl hXl, hchar k Xk hXk, ?_, ?_⟩
    · show ¬ Cardinal.mk (Set.univ : Set (ℕ → ℕ)) < l
      rw [huniv]
      exact not_lt.mpr hl.le
    · show ¬ Cardinal.mk (Set.univ : Set (ℕ → ℕ)) < k
      rw [huniv]
      exact not_lt.mpr (hkl.trans hl).le
    · intro hO
      have : Cardinal.mk Xl < l := hO Xl (hXl ▸ hl)
      rw [hXl] at this
      exact absurd this (lt_irrefl _)
    · rw [hchar l Xl hXl, hchar k Xk hXk]
      exact not_le.mpr hkl
  · apply A
    rintro ⟨f, hf⟩
    have h := hf (fun n => f n + 1) (Set.mem_univ _)
    rw [show {n | f n < f n + 1} = Set.univ from Set.eq_univ_of_forall fun n => Nat.lt_succ_self _]
      at h
    exact Set.infinite_univ h
