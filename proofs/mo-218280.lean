import OMAStatements.S_mo_218280
import Mathlib

/-!
On each level (fixed semilength) keep the given distance. Between levels, add the two finite
level bounds (sum of all distances in the level), plus one, plus a penalty
1 / (2 * (depth + 1)) for each endpoint; the penalty decreases with depth.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  obtain ⟨Dn, hDn0, hDn⟩ : ∃ Dn : ℕ → ℝ, (∀ n, 0 ≤ Dn n) ∧
      ∀ x y : DyckWord, x.semilength = y.semilength → (ρ.dist x y : ℝ) ≤ Dn x.semilength := by
    refine ⟨fun n => ∑ p : {p : DyckWord // p.semilength = n},
      ∑ q : {q : DyckWord // q.semilength = n}, (ρ.dist p.1 q.1 : ℝ), ?_, ?_⟩
    · intro n
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · intro x y hxy
      have h1 : (ρ.dist x y : ℝ) ≤ ∑ q : {q : DyckWord // q.semilength = x.semilength},
          (ρ.dist x q.1 : ℝ) :=
        Finset.single_le_sum (f := fun q : {q : DyckWord // q.semilength = x.semilength} =>
          (ρ.dist x q.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ ⟨y, hxy.symm⟩)
      have h2 : (∑ q : {q : DyckWord // q.semilength = x.semilength}, (ρ.dist x q.1 : ℝ)) ≤
          ∑ p : {p : DyckWord // p.semilength = x.semilength},
          ∑ q : {q : DyckWord // q.semilength = x.semilength}, (ρ.dist p.1 q.1 : ℝ) :=
        Finset.single_le_sum (f := fun p : {p : DyckWord // p.semilength = x.semilength} =>
          ∑ q : {q : DyckWord // q.semilength = x.semilength}, (ρ.dist p.1 q.1 : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ ⟨x, rfl⟩)
      exact h1.trans h2
  obtain ⟨δ, hδpos, hδhalf, hδmono⟩ : ∃ δ : DyckWord → ℝ, (∀ x, 0 < δ x) ∧
      (∀ x, δ x ≤ 1 / 2) ∧ ∀ y z, OMA.S_mo_218280.depth z < OMA.S_mo_218280.depth y →
        δ y < δ z := by
    refine ⟨fun x => 1 / (2 * ((OMA.S_mo_218280.depth x : ℝ) + 1)), ?_, ?_, ?_⟩
    · intro x
      positivity
    · intro x
      have h0 : (0 : ℝ) ≤ OMA.S_mo_218280.depth x := Nat.cast_nonneg _
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · intro y z h
      have h' : (OMA.S_mo_218280.depth z : ℝ) < OMA.S_mo_218280.depth y := by exact_mod_cast h
      have h0 : (0 : ℝ) ≤ OMA.S_mo_218280.depth z := Nat.cast_nonneg _
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  obtain ⟨d, hsame, hdiff⟩ : ∃ d : DyckWord → DyckWord → ℝ,
      (∀ x y, x.semilength = y.semilength → d x y = ρ.dist x y) ∧
      (∀ x y, x.semilength ≠ y.semilength →
        d x y = Dn x.semilength + Dn y.semilength + 1 + δ x + δ y) := by
    refine ⟨fun x y => if x.semilength = y.semilength then (ρ.dist x y : ℝ) else
      Dn x.semilength + Dn y.semilength + 1 + δ x + δ y, ?_, ?_⟩
    · intro x y h
      simp only [if_pos h]
    · intro x y h
      simp only [if_neg h]
  have hge1 : ∀ x y : DyckWord, x.semilength = y.semilength → x ≠ y →
      (1 : ℝ) ≤ ρ.dist x y := by
    intro x y h hne
    have : ρ.dist x y ≠ 0 := fun h0 => hne (ρ.eq_of_zero x y h h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hδle : ∀ x y : DyckWord, x.semilength = y.semilength → δ x ≤ ρ.dist x y + δ y := by
    intro x y h
    by_cases hxy : x = y
    · subst hxy
      rw [ρ.self]
      simp
    · linarith [hge1 x y h hxy, hδhalf x, hδpos y]
  have h6 : ∀ x y z : DyckWord, x.semilength ≠ y.semilength → y.semilength = z.semilength →
      OMA.S_mo_218280.depth z < OMA.S_mo_218280.depth y → d x y < d x z := by
    intro x y z hxy hyz hlt
    rw [hdiff x y hxy, hdiff x z (fun h => hxy (h.trans hyz.symm)), hyz]
    linarith [hδmono y z hlt]
  refine ⟨d, ?_, ?_, ?_, ?_, hsame, h6, ?_⟩
  · intro x y
    by_cases h : x.semilength = y.semilength
    · rw [hsame x y h]
      exact Nat.cast_nonneg _
    · rw [hdiff x y h]
      linarith [hDn0 x.semilength, hDn0 y.semilength, hδpos x, hδpos y]
  · intro x y
    constructor
    · intro h0
      by_cases h : x.semilength = y.semilength
      · rw [hsame x y h] at h0
        exact ρ.eq_of_zero x y h (by exact_mod_cast h0)
      · rw [hdiff x y h] at h0
        linarith [hDn0 x.semilength, hDn0 y.semilength, hδpos x, hδpos y]
    · intro h
      subst h
      rw [hsame x x rfl, ρ.self]
      simp
  · intro x y
    by_cases h : x.semilength = y.semilength
    · rw [hsame x y h, hsame y x h.symm, ρ.symm x y h]
    · rw [hdiff x y h, hdiff y x (Ne.symm h)]
      ring
  · intro x y z
    by_cases hab : x.semilength = y.semilength
    · by_cases hbc : y.semilength = z.semilength
      · rw [hsame x z (hab.trans hbc), hsame x y hab, hsame y z hbc]
        exact_mod_cast ρ.triangle x y z hab hbc
      · have hac : x.semilength ≠ z.semilength := fun h => hbc (hab.symm.trans h)
        rw [hdiff x z hac, hsame x y hab, hdiff y z hbc, hab]
        linarith [hδle x y hab]
    · by_cases hbc : y.semilength = z.semilength
      · have hac : x.semilength ≠ z.semilength := fun h => hab (h.trans hbc.symm)
        rw [hdiff x z hac, hsame y z hbc, hdiff x y hab, hbc]
        have := hδle z y hbc.symm
        rw [ρ.symm z y hbc.symm] at this
        linarith
      · by_cases hac : x.semilength = z.semilength
        · rw [hsame x z hac, hdiff x y hab, hdiff y z hbc]
          linarith [hDn x z hac, hDn0 y.semilength, hDn0 z.semilength, hδpos x, hδpos y,
            hδpos z]
        · rw [hdiff x z hac, hdiff x y hab, hdiff y z hbc]
          linarith [hDn0 y.semilength, hδpos y]
  · exact h6 _ _ _ (by decide) (by decide) (by decide)
