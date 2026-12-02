import OMAStatements.S_arxiv_2204_04976
import Mathlib

/-!
Case analysis on whether each point is smooth. If m₁ = 1 then the equation reads (c - 1) m₂ = a₂ + 2,
which forces c = 4 when m₂ = 1 and c = 2, a₂ = m₂ - 2 otherwise; coprimality then makes m₂ odd.
If 1 < m₁ then the bounds a_i < m_i give c m₁ m₂ < 2 m₁ m₂, so c = 1, and the parity of m₁ + m₂
follows by reducing the equation mod 2, using that m_i and a_i are not both even.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h1 h2 hc1 hc2 hle h
  have e1 : ¬ (2 ∣ m₁ ∧ 2 ∣ a₁) := fun ⟨x, y⟩ => by
    have := Nat.dvd_gcd x y
    rw [Nat.Coprime.gcd_eq_one hc1] at this
    omega
  have e2 : ¬ (2 ∣ m₂ ∧ 2 ∣ a₂) := fun ⟨x, y⟩ => by
    have := Nat.dvd_gcd x y
    rw [Nat.Coprime.gcd_eq_one hc2] at this
    omega
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hm1, ha1, ha1'⟩
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨hm2, ha2, ha2'⟩
    · have hc4 : c = 4 := by
        push_cast at h
        omega
      subst hc4
      exact ⟨⟨1, rfl⟩, fun _ _ => rfl, fun _ h' => by omega, fun h' => by omega⟩
    · have hc2' : c = 2 := by
        rcases (show c = 1 ∨ c = 2 ∨ 3 ≤ c by omega) with hc' | hc' | hc'
        · subst hc'
          push_cast at h
          omega
        · exact hc'
        · have h3 : (3:ℤ) * m₂ ≤ c * m₂ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
          push_cast at h
          have : (2:ℤ) ≤ m₂ := by exact_mod_cast hm2
          have : (a₂:ℤ) < m₂ := by exact_mod_cast ha2'
          nlinarith
      subst hc2'
      push_cast at h
      have hodd : ¬ 2 ∣ m₂ := fun hd => e2 ⟨hd, by omega⟩
      refine ⟨?_, fun _ h' => by omega, fun _ _ => ⟨rfl, m₂ / 2, by omega, by omega, by omega⟩,
        fun h' => by omega⟩
      rw [Nat.even_iff]
      omega
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨hm2, ha2, ha2'⟩
    · exfalso
      omega
    · have hc1' : c = 1 := by
        by_contra hne
        have hC : (2:ℤ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
        have hM1 : (2:ℤ) ≤ m₁ := by exact_mod_cast hm1
        have hM2 : (2:ℤ) ≤ m₂ := by exact_mod_cast hm2
        have hA1 : (a₁:ℤ) + 1 ≤ m₁ := by exact_mod_cast ha1'
        have hA2 : (a₂:ℤ) + 1 ≤ m₂ := by exact_mod_cast ha2'
        have p1 : (m₁:ℤ) * (a₂ + 1) ≤ m₁ * m₂ := mul_le_mul_of_nonneg_left hA2 (by positivity)
        have p2 : (m₂:ℤ) * (a₁ + 1) ≤ m₂ * m₁ := mul_le_mul_of_nonneg_left hA1 (by positivity)
        have p3 : 2 * ((m₁:ℤ) * m₂) ≤ c * (m₁ * m₂) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
        nlinarith
      subst hc1'
      refine ⟨?_, fun h' => by omega, fun h' => by omega, fun _ => rfl⟩
      rw [Nat.even_iff]
      obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' m₁ <;>
        obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m₂ <;>
        obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' a₁ <;>
        obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' a₂ <;>
        push_cast at h <;> ring_nf at h <;> omega
