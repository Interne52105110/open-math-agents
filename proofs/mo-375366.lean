import OMAStatements.S_mo_375366
import Mathlib

/-!
Case analysis on the del Pezzo surface.  For `P²` and `P¹ × P¹` everything is explicit integer
arithmetic.  For `Bl_r P²` the witnesses are built from the first exceptional class `E₁`
(index `0`, available since `1 ≤ r`): `F = H - E₁` is the conic-bundle class.  Nefness of `F`
against any lattice vector `L = (a, b)` with `L² = -1`, `-K·L = 1` follows from Cauchy-Schwarz
on the other `r - 1 ≤ 7` coordinates.
-/

open OMA.S_mo_375366 in
theorem OMA.solution : type_of% @OMA.S_mo_375366.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S
    cases S with
    | P2 =>
      refine ⟨?_, fun D => Dvd.intro _ rfl, ?_, ?_⟩
      · show (3 : ℤ) * 3 = 9
        norm_num
      · intro (D : ℤ)
        show (3 : ℤ) ∣ 3 * D
        exact dvd_mul_right 3 D
      · refine ⟨(1 : ℤ), ?_⟩
        show (3 : ℤ) * 1 = 3
        norm_num
    | P1xP1 =>
      refine ⟨?_, fun D => Dvd.intro _ rfl, ?_, ?_⟩
      · show (2 : ℤ) * 2 + 2 * 2 = 8
        norm_num
      · intro (D : ℤ × ℤ)
        obtain ⟨a, b⟩ := D
        show (2 : ℤ) ∣ 2 * b + 2 * a
        exact ⟨b + a, by ring⟩
      · refine ⟨((1 : ℤ), (0 : ℤ)), ?_⟩
        show (2 : ℤ) * 0 + 2 * 1 = 2
        norm_num
    | Bl r h1 h8 =>
      refine ⟨?_, fun D => Dvd.intro _ rfl, ?_, ?_⟩
      · show (3 : ℤ) * 3 - ∑ _i : Fin r, (1 : ℤ) * 1 = 9 - (r : ℤ)
        simp
      · intro D
        show (1 : ℤ) ∣ _
        exact one_dvd _
      · refine ⟨((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (2 : ℤ) else 0), ?_⟩
        show (3 : ℤ) * 1 - ∑ i : Fin r, (1 : ℤ) * (if i = ⟨0, h1⟩ then (2 : ℤ) else 0) = 1
        simp
  · intro (D : ℤ)
    show (3 : ℤ) ∣ 3 * D
    exact dvd_mul_right 3 D
  · rintro ⟨D, hD⟩
    change (3 : ℤ) * D = 4 at hD
    omega
  · intro (D : ℤ) h
    change D * D = 0 at h
    exact mul_self_eq_zero.mp h
  · intro S
    cases S with
    | P2 =>
      refine ⟨⟨fun h => absurd rfl h, ?_⟩, ⟨fun h => absurd rfl h, ?_⟩,
        ⟨fun h => absurd rfl h, ?_⟩⟩
      · intro h
        change (3 : ℤ) ∣ 4 at h
        omega
      · rintro ⟨D, hD⟩
        change (3 : ℤ) * D = 4 at hD
        omega
      · rintro ⟨F, hF, hF2, -⟩
        change F ≠ (0 : ℤ) at hF
        change F * F = 0 at hF2
        exact absurd (mul_self_eq_zero.mp hF2) hF
    | P1xP1 =>
      have hne : DelPezzoSurface.P1xP1 ≠ DelPezzoSurface.P2 := by
        intro h
        cases h
      refine ⟨⟨fun _ => ?_, fun _ => hne⟩, ⟨fun _ => ?_, fun _ => hne⟩,
        ⟨fun _ => ?_, fun _ => hne⟩⟩
      · show (2 : ℤ) ∣ 4
        exact ⟨2, by norm_num⟩
      · refine ⟨((1 : ℤ), (1 : ℤ)), ?_⟩
        show (2 : ℤ) * 1 + 2 * 1 = 4
        norm_num
      · refine ⟨((1 : ℤ), (0 : ℤ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          have h' := congrArg Prod.fst h
          change (1 : ℤ) = 0 at h'
          omega
        · show (1 : ℤ) * 0 + 0 * 1 = 0
          norm_num
        · show (2 : ℤ) * 0 + 2 * 1 = 2
          norm_num
        · show (2 : ℤ) * ((1 : ℤ) * 0 + 0 * 1) = 0
          norm_num
        · show (2 : ℤ) * ((2 : ℤ) * 0 + 2 * 1) = 4
          norm_num
        · intro (L : ℤ × ℤ) hL1 _
          obtain ⟨a, b⟩ := L
          change a * b + b * a = -1 at hL1
          rw [mul_comm b a] at hL1
          omega
    | Bl r h1 h8 =>
      have hne : DelPezzoSurface.Bl r h1 h8 ≠ DelPezzoSurface.P2 := by
        intro h
        cases h
      refine ⟨⟨fun _ => ?_, fun _ => hne⟩, ⟨fun _ => ?_, fun _ => hne⟩,
        ⟨fun _ => ?_, fun _ => hne⟩⟩
      · show (1 : ℤ) ∣ 4
        exact one_dvd _
      · refine ⟨((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (-1 : ℤ) else 0), ?_⟩
        show (3 : ℤ) * 1 - ∑ i : Fin r, (1 : ℤ) * (if i = ⟨0, h1⟩ then (-1 : ℤ) else 0) = 4
        simp
      · have hFF : inter (DelPezzoSurface.Bl r h1 h8)
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0)
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 0 := by
          show (1 : ℤ) * 1 - ∑ i : Fin r, (if i = ⟨0, h1⟩ then (1 : ℤ) else 0) *
            (if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 0
          simp
        have hKF : inter (DelPezzoSurface.Bl r h1 h8)
            (antiCan (DelPezzoSurface.Bl r h1 h8))
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 2 := by
          show (3 : ℤ) * 1 - ∑ i : Fin r, (1 : ℤ) * (if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 2
          simp
        refine ⟨((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0),
          ?_, hFF, hKF, ?_, ?_, ?_⟩
        · intro h
          have h' := congrArg Prod.fst h
          change (1 : ℤ) = 0 at h'
          omega
        · show (2 : ℤ) * inter (DelPezzoSurface.Bl r h1 h8)
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0)
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 0
          rw [hFF]
          norm_num
        · show (2 : ℤ) * inter (DelPezzoSurface.Bl r h1 h8)
            (antiCan (DelPezzoSurface.Bl r h1 h8))
            ((1 : ℤ), fun i : Fin r => if i = ⟨0, h1⟩ then (1 : ℤ) else 0) = 4
          rw [hKF]
          norm_num
        · intro (L : ℤ × (Fin r → ℤ)) hL1 hL2
          obtain ⟨a, b⟩ := L
          change a * a - ∑ i : Fin r, b i * b i = -1 at hL1
          change (3 : ℤ) * a - ∑ i : Fin r, (1 : ℤ) * b i = 1 at hL2
          show 0 ≤ (1 : ℤ) * a - ∑ i : Fin r, (if i = ⟨0, h1⟩ then (1 : ℤ) else 0) * b i
          have hs : ∑ i : Fin r, (if i = ⟨0, h1⟩ then (1 : ℤ) else 0) * b i = b ⟨0, h1⟩ := by
            simp
          rw [hs]
          simp only [one_mul, ← sq] at hL1 hL2
          have m0 : (⟨0, h1⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
          have d1 := Finset.add_sum_erase Finset.univ b m0
          have d2 := Finset.add_sum_erase Finset.univ (fun i => b i ^ 2) m0
          have hcard : (((Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩).card : ℤ) ≤ 7 := by
            rw [Finset.card_erase_of_mem m0, Finset.card_univ, Fintype.card_fin]
            omega
          have hQ0 : 0 ≤ ∑ x ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩, b x ^ 2 :=
            Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
          have hcs := sq_sum_le_card_mul_sum_sq
            (s := (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩) (f := b)
          have hCS : (∑ x ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩, b x) ^ 2 ≤
              7 * ∑ x ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩, b x ^ 2 :=
            le_trans hcs (mul_le_mul_of_nonneg_right hcard hQ0)
          have hT : ∑ x ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩, b x =
              3 * a - 1 - b ⟨0, h1⟩ := by linarith
          have hQ : ∑ x ∈ (Finset.univ : Finset (Fin r)).erase ⟨0, h1⟩, b x ^ 2 =
              a ^ 2 + 1 - b ⟨0, h1⟩ ^ 2 := by linarith
          rw [hT, hQ] at hCS
          by_contra hneg
          have hlt : a + 1 ≤ b ⟨0, h1⟩ := by omega
          nlinarith [sq_nonneg (8 * a + 10 * (b ⟨0, h1⟩ - a) - 4),
            mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr hlt)]
