import OMAStatements.S_mo_332530
import Mathlib

/-!
Elementary linear algebra over `ZMod p`. The unramified condition on the second coordinate
forces the lower row of every `ρ σ` to be `(0, 1)`, so the determinant equals the upper left
entry, which is therefore `χ σ`. For odd `p`, `2` is a unit and `χ σ₀ = -1` for some `σ₀`, which
gives nontriviality, the augmentation description and the universal property. For `p = 2`
everything is a finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332530.main := by
  have hodd2 : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → (2 : ZMod p) ≠ 0 := by
    intro p hp hodd h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have h3 := Nat.le_of_dvd (by norm_num) h'
    have h4 := hp.two_le
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · rintro ⟨u, ⟨v, huv⟩, hu1⟩
      rcases hp.eq_two_or_odd with h2 | h2
      · subst h2
        revert u v
        decide
      · exact h2
    · intro hodd
      refine ⟨-1, ⟨-1, by ring⟩, ?_⟩
      intro h
      apply hodd2 p hp hodd
      linear_combination -h
  · decide
  · intro p hp I ρ χ act detM π hπ hdet
    have hc : ∀ σ, (ρ σ).2.2.1 = 0 := by
      intro σ
      have h := hπ σ (1, 0)
      simp only [act, π, mul_one, mul_zero, add_zero] at h
      exact h
    have hd : ∀ σ, (ρ σ).2.2.2 = 1 := by
      intro σ
      have h := hπ σ (0, 1)
      simp only [act, π, mul_one, mul_zero, zero_add] at h
      exact h
    have ha : ∀ σ, (ρ σ).1 = χ σ := by
      intro σ
      have h := hdet σ
      simp only [detM] at h
      rw [hc σ, hd σ, mul_one, mul_zero, sub_zero] at h
      exact h
    have key : ∀ σ x, act (ρ σ) (x, 0) = (χ σ * x, 0) := by
      intro σ x
      simp only [act]
      rw [ha σ, hc σ]
      simp only [mul_zero, add_zero, zero_mul]
    refine ⟨key, ?_⟩
    intro hodd hsurj
    have : Fact p.Prime := ⟨hp⟩
    have h2 := hodd2 p hp hodd
    obtain ⟨σ0, hσ0⟩ := hsurj (-1) ⟨-1, by ring⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨σ0, (1, 0), rfl, ?_⟩
      intro h
      rw [key σ0, hσ0] at h
      have h' : (-1 : ZMod p) * 1 = 1 := congrArg Prod.fst h
      exact h2 (by linear_combination -h')
    · intro w
      constructor
      · intro hw
        refine ⟨σ0, (-w.1 / 2, 0), ?_⟩
        rw [key σ0, hσ0]
        refine Prod.ext ?_ ?_
        · show -1 * (-w.1 / 2) - (-w.1 / 2) = w.1
          linear_combination w.1 * (mul_inv_cancel₀ h2)
        · show (0 : ZMod p) - 0 = w.2
          rw [sub_self]
          exact hw.symm
      · rintro ⟨σ, v, rfl⟩
        show (act (ρ σ) v).2 - v.2 = 0
        rw [sub_eq_zero]
        exact hπ σ v
    · intro W addW zeroW hid hcanc f hf
      constructor
      · intro hinv
        have hzero : ∀ x : ZMod p, f (x, 0) = zeroW := by
          intro x
          have e1 := hf (-x / 2, 0) (x, 0)
          have e2 := hinv σ0 (-x / 2, 0)
          rw [key σ0, hσ0] at e2
          have e3 : (((-x / 2, (0 : ZMod p)).1 + (x, (0 : ZMod p)).1,
              (-x / 2, (0 : ZMod p)).2 + (x, (0 : ZMod p)).2) : ZMod p × ZMod p) =
              (-1 * (-x / 2), 0) := by
            refine Prod.ext ?_ ?_
            · show -x / 2 + x = -1 * (-x / 2)
              linear_combination (-x) * (mul_inv_cancel₀ h2)
            · show (0 : ZMod p) + 0 = 0
              rw [add_zero]
          rw [e3, e2] at e1
          exact hcanc _ _ e1.symm
        refine ⟨fun y => f (0, y), ?_, ?_, ?_⟩
        · intro y₁ y₂
          have e := hf (0, y₁) (0, y₂)
          show f (0, y₁ + y₂) = addW (f (0, y₁)) (f (0, y₂))
          rw [← e]
          congr 1
          exact Prod.ext (zero_add 0).symm rfl
        · intro v
          show f v = f (0, v.2)
          have e := hf (v.1, 0) (0, v.2)
          rw [hzero, hid] at e
          rw [← e]
          congr 1
          exact Prod.ext (add_zero _).symm (zero_add _).symm
        · intro g' hg' y
          exact (hg' (0, y)).symm
      · rintro ⟨g, -, hfg, -⟩ σ v
        rw [hfg, hfg]
        exact congrArg g (hπ σ v)
  · intro I ρ χ
    dsimp only
    intro hπ hdet hunit σ x
    obtain ⟨u, hu⟩ := hunit σ
    have h1 := hπ σ (1, 0)
    have h2 := hπ σ (0, 1)
    have h3 := hdet σ
    generalize ρ σ = M at h1 h2 h3 ⊢
    generalize χ σ = c at h3 hu
    obtain ⟨a, b, c', d⟩ := M
    revert a b c' d c u x
    decide
  · refine ⟨Unit, fun _ => (1, 0, 0, 1), fun _ => 1, ?_⟩
    dsimp only
    decide
