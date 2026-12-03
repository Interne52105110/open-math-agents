import OMAStatements.S_oeis_a308344
import Mathlib

/-!
Every lesser twin prime other than 3 is congruent to 5 mod 6, and `6 m + 5` is a lesser twin
prime exactly when `m + 1` is a twin rank. By induction on `m`, the number of lesser twin primes
below `6 m + 5` is one more than the number of twin ranks below `m + 1`. Through `Nat.count`
and `Nat.nth` this gives `nth IsLesserTwinPrime (k + 1) = 6 * nth IsTwinRank k - 1` (both sides
being `0` when the twin ranks run out). The arithmetic identity `((6 m - 1) ^ 2 - 1) / 24 =
m (3 m - 1) / 2` concludes.
-/

open OMA.S_oeis_a308344 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  classical
  have h0 : ¬IsLesserTwinPrime 0 := fun h => Nat.not_prime_zero (And.left h)
  have h1 : ¬IsLesserTwinPrime 1 := fun h => Nat.not_prime_one (And.left h)
  have h2 : ¬IsLesserTwinPrime 2 := fun h => by
    have := And.right h
    norm_num at this
  have h3 : IsLesserTwinPrime 3 := ⟨by norm_num, by norm_num⟩
  have h4 : ¬IsLesserTwinPrime 4 := fun h => by
    have := And.left h
    norm_num at this
  have a1 : Nat.count IsLesserTwinPrime 1 = 0 :=
    (Nat.count_succ_eq_count h0).trans (Nat.count_zero _)
  have a2 : Nat.count IsLesserTwinPrime 2 = 0 := (Nat.count_succ_eq_count h1).trans a1
  have a3 : Nat.count IsLesserTwinPrime 3 = 0 := (Nat.count_succ_eq_count h2).trans a2
  have a4 : Nat.count IsLesserTwinPrime 4 = 1 :=
    (Nat.count_succ_eq_succ_count h3).trans (by rw [a3])
  have e5 : Nat.count IsLesserTwinPrime 5 = 1 := (Nat.count_succ_eq_count h4).trans a4
  have hmod : ∀ x, IsLesserTwinPrime x → x = 3 ∨ x % 6 = 5 := by
    intro x hx
    have hp := And.left hx
    have hp2 := And.right hx
    have d2 : x % 2 = 0 → x = 2 := fun h =>
      ((hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
    have d3 : x % 3 = 0 → x = 3 := fun h =>
      ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
    have d3' : (x + 2) % 3 = 0 → x + 2 = 3 := fun h =>
      ((hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
    have n2 : x ≠ 2 := by
      rintro rfl
      norm_num at hp2
    have n1 : x ≠ 1 := by
      rintro rfl
      exact Nat.not_prime_one hp
    have h6 : x % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)
      with h | h | h | h | h | h
    · exact absurd (d2 (by omega)) n2
    · exact absurd (by have := d3' (by omega); omega) n1
    · exact absurd (d2 (by omega)) n2
    · exact Or.inl (d3 (by omega))
    · exact absurd (d2 (by omega)) n2
    · exact Or.inr h
  have hT : ∀ m, IsTwinRank (m + 1) ↔ IsLesserTwinPrime (6 * m + 5) := by
    intro m
    show (1 ≤ m + 1 ∧ (6 * (m + 1) - 1).Prime ∧ (6 * (m + 1) + 1).Prime) ↔
      ((6 * m + 5).Prime ∧ (6 * m + 5 + 2).Prime)
    rw [show 6 * (m + 1) - 1 = 6 * m + 5 by omega, show 6 * (m + 1) + 1 = 6 * m + 5 + 2 by omega]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hT0 : ¬IsTwinRank 0 := fun h => by
    have := And.left h
    omega
  have hc : ∀ m, Nat.count IsLesserTwinPrime (6 * m + 5) = Nat.count IsTwinRank (m + 1) + 1 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.count_succ_eq_count hT0, Nat.count_zero]
      exact e5
    | succ m ih =>
      have e6 : ¬IsLesserTwinPrime (6 * m + 6) := fun h => by
        rcases hmod _ h with h' | h' <;> omega
      have e7 : ¬IsLesserTwinPrime (6 * m + 7) := fun h => by
        rcases hmod _ h with h' | h' <;> omega
      have e8 : ¬IsLesserTwinPrime (6 * m + 8) := fun h => by
        rcases hmod _ h with h' | h' <;> omega
      have e9 : ¬IsLesserTwinPrime (6 * m + 9) := fun h => by
        rcases hmod _ h with h' | h' <;> omega
      have e10 : ¬IsLesserTwinPrime (6 * m + 10) := fun h => by
        rcases hmod _ h with h' | h' <;> omega
      have key : Nat.count IsLesserTwinPrime (6 * (m + 1) + 5) =
          Nat.count IsLesserTwinPrime (6 * m + 6) := by
        rw [show 6 * (m + 1) + 5 = 6 * m + 10 + 1 by omega, Nat.count_succ_eq_count e10,
          show 6 * m + 10 = 6 * m + 9 + 1 by omega, Nat.count_succ_eq_count e9,
          show 6 * m + 9 = 6 * m + 8 + 1 by omega, Nat.count_succ_eq_count e8,
          show 6 * m + 8 = 6 * m + 7 + 1 by omega, Nat.count_succ_eq_count e7,
          show 6 * m + 7 = 6 * m + 6 + 1 by omega, Nat.count_succ_eq_count e6]
      by_cases h : IsLesserTwinPrime (6 * m + 5)
      · rw [key, show 6 * m + 6 = 6 * m + 5 + 1 by omega, Nat.count_succ_eq_succ_count h, ih,
          Nat.count_succ_eq_succ_count ((hT m).2 h)]
      · rw [key, show 6 * m + 6 = 6 * m + 5 + 1 by omega, Nat.count_succ_eq_count h, ih,
          Nat.count_succ_eq_count (fun ht => h ((hT m).1 ht))]
  have hkey : ∀ k, Nat.nth IsLesserTwinPrime (k + 1) = 6 * Nat.nth IsTwinRank k - 1 := by
    intro k
    by_cases hz : Nat.nth IsTwinRank k = 0
    · rw [hz]
      show Nat.nth IsLesserTwinPrime (k + 1) = 0
      by_contra hne
      have hmem := Nat.nth_mem_of_ne_zero hne
      have hcnt : Nat.count IsLesserTwinPrime (Nat.nth IsLesserTwinPrime (k + 1)) = k + 1 :=
        Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hne)
      rcases hmod _ hmem with h3' | h5
      · rw [h3', a3] at hcnt
        omega
      · obtain ⟨m, hm⟩ : ∃ m, Nat.nth IsLesserTwinPrime (k + 1) = 6 * m + 5 :=
          ⟨Nat.nth IsLesserTwinPrime (k + 1) / 6, by omega⟩
        rw [hm] at hcnt hmem
        have hTm := (hT m).2 hmem
        have hc' : Nat.count IsTwinRank (m + 1) = k := by
          have := hc m
          omega
        have := Nat.nth_count hTm
        rw [hc'] at this
        omega
    · have hmem := Nat.nth_mem_of_ne_zero hz
      have hcnt : Nat.count IsTwinRank (Nat.nth IsTwinRank k) = k :=
        Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hz)
      obtain ⟨m, hm⟩ : ∃ m, Nat.nth IsTwinRank k = m + 1 := ⟨Nat.nth IsTwinRank k - 1, by omega⟩
      rw [hm] at hmem hcnt ⊢
      have hL := (hT m).1 hmem
      have h1' : Nat.count IsLesserTwinPrime (6 * m + 5) = k + 1 := by rw [hc m, hcnt]
      have := Nat.nth_count hL
      rw [h1'] at this
      omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [A001359, A002822, Nat.add_sub_cancel]
  rw [hkey k]
  generalize Nat.nth IsTwinRank k = m
  obtain _ | m := m
  · rfl
  · have e1 : (6 * (m + 1) - 1) ^ 2 - 1 = 12 * ((m + 1) * (3 * (m + 1) - 1)) := by
      rw [show 6 * (m + 1) - 1 = 6 * m + 5 by omega, show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [e1]
    show 12 * ((m + 1) * (3 * (m + 1) - 1)) / 24 = (m + 1) * (3 * (m + 1) - 1) / 2
    generalize (m + 1) * (3 * (m + 1) - 1) = X
    omega
