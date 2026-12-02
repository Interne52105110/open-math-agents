import OMAStatements.S_mo_287565
import Mathlib

/-!
Let `D` be the set of the `n * (n - 1)` ordered pairs `(i, j)` with `i ≠ j`. The difference
`x j - x i` of such a pair is a nonzero element of `G` since `x` is injective. By the pigeonhole
principle some nonzero `t` is the difference of at least `n * (n - 1) / (card G - 1)` pairs; let
`P` be the set of these pairs. Both projections are injective on `P` (as `x j = x i + t`), and
`x p.1 - x q.1 = x p.2 - x q.2` for `p, q ∈ P`, so the difference embedding gives the symmetry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hx
  classical
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin n × Fin n), D = Finset.univ.offDiag := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Finset G, T = Finset.univ.erase 0 := ⟨_, rfl⟩
  have hmemD : ∀ p, p ∈ D ↔ p.1 ≠ p.2 := by
    intro p
    rw [hDdef, Finset.mem_offDiag]
    simp
  have hmemT : ∀ g, g ∈ T ↔ g ≠ 0 := by
    intro g
    rw [hTdef, Finset.mem_erase]
    simp
  have hD : D.card = n * (n - 1) := by
    rw [hDdef, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hT : T.card = Fintype.card G - 1 := by
    rw [hTdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hmaps : ∀ p ∈ D, (fun p : Fin n × Fin n => x p.2 - x p.1) p ∈ T := by
    intro p hp
    exact (hmemT _).mpr fun h => (hmemD p).mp hp (x.injective (sub_eq_zero.mp h).symm)
  have hne : T.Nonempty :=
    ⟨_, hmaps (⟨0, by omega⟩, ⟨1, by omega⟩)
      ((hmemD _).mpr fun h => absurd (Fin.mk.inj h) (by norm_num))⟩
  have hct : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hne.card_pos
  have hex : ∃ t ∈ T, ∃ P : Finset (Fin n × Fin n),
      D.card ≤ P.card * T.card ∧ ∀ p ∈ P, p ∈ D ∧ x p.2 - x p.1 = t := by
    obtain ⟨t, ht, hP⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (b := (D.card : ℚ) / T.card) hmaps hne
      (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hct.ne'])
    have h1 := (div_le_iff₀ hct).mp hP
    rw [← Nat.cast_mul, Nat.cast_le] at h1
    exact ⟨t, ht, _, h1, fun p hp => Finset.mem_filter.mp hp⟩
  obtain ⟨t, ht, P, hPc, hPm⟩ := hex
  refine ⟨t, P, (hmemT t).mp ht, fun p hp => eq_add_of_sub_eq' (hPm p hp).2,
    ⟨?_, ?_, fun p hp => (hmemD p).mp (hPm p hp).1, ?_⟩, ?_⟩
  · intro p hp q hq h
    refine Prod.ext h (x.injective ?_)
    rw [eq_add_of_sub_eq' (hPm p hp).2, eq_add_of_sub_eq' (hPm q hq).2, h]
  · intro p hp q hq h
    refine Prod.ext (x.injective ?_) h
    rw [eq_sub_of_add_eq (eq_add_of_sub_eq' (hPm p hp).2).symm,
      eq_sub_of_add_eq (eq_add_of_sub_eq' (hPm q hq).2).symm, h]
  · intro p hp q hq
    apply hx
    rw [eq_add_of_sub_eq' (hPm p hp).2, eq_add_of_sub_eq' (hPm q hq).2]
    abel
  · rw [← hD, ← hT, mul_comm]
    exact hPc
