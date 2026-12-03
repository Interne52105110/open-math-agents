import OMAStatements.S_arxiv_2507_08970
import Mathlib

/-!
Hermite normal form in size two. Write M = !![p, q; r, s] and g = gcd(p, r) > 0 (g = 0 would force
det M = 0), with Bezout g = p * u + r * v, p = g * p', r = g * r', so p' * u + r' * v = 1.
Then U = !![u, v; -r', p'] has determinant 1 and U * M = !![g, u*q + v*s; 0, -r'*q + p'*s].
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_08970.main := by
  intro l M hl hM
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s : ℤ, M = !![p, q; r, s] :=
    ⟨M 0 0, M 0 1, M 1 0, M 1 1, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hM
  have hB := Int.gcd_eq_gcd_ab p r
  have h1 : (Int.gcd p r : ℤ) ∣ p := Int.gcd_dvd_left ..
  have h2 : (Int.gcd p r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ Int.gcd p r := Int.natCast_nonneg _
  generalize (Int.gcd p r : ℤ) = g at hB h1 h2 hg0
  generalize Int.gcdA p r = u at hB
  generalize Int.gcdB p r = v at hB
  obtain ⟨p', rfl⟩ := h1
  obtain ⟨r', rfl⟩ := h2
  have hgpos : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · subst h
      have : l = 0 := by rw [← hM]; ring
      linarith
  have hc : p' * u + r' * v = 1 := by
    apply mul_left_cancel₀ hgpos.ne'
    linear_combination -hB
  refine ⟨!![u, v; -r', p'], ?_, g, u * q + v * s, -r' * q + p' * s, hgpos, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hc
  · linear_combination hM
  · have e1 : u * (g * p') + v * (g * r') = g := by linear_combination -hB
    have e3 : -r' * (g * p') + p' * (g * r') = 0 := by ring
    rw [Matrix.mul_fin_two, e1, e3]
