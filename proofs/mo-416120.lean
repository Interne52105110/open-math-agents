import OMAStatements.S_mo_416120
import Mathlib

/-!
Polarization shows that `I` preserves the real part of the inner product. The hypothesis then
gives `re⟪w, i • I y⟫ ^ 2 = re⟪w, I (i • y)⟫ ^ 2` for every `w` (surjectivity), which forces
`I (i • y) = ± i • I y` pointwise. A vector space is not the union of two proper subspaces, so
the sign is global, and real linearity gives complex linearity or antilinearity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416120.main := by
  intro E _ _ I hbij hI hH
  have hn : ∀ a : E, (inner ℂ a a).re = ‖a‖ ^ 2 := fun a => inner_self_eq_norm_sq (𝕜 := ℂ) a
  have hre : ∀ a b : E, (inner ℂ (I a) (I b)).re = (inner ℂ a b).re := by
    intro a b
    have h1 : ‖I a + I b‖ ^ 2 = ‖I a‖ ^ 2 + 2 * (inner ℂ (I a) (I b)).re + ‖I b‖ ^ 2 :=
      @norm_add_sq ℂ _ _ _ _ (I a) (I b)
    have h2 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (inner ℂ a b).re + ‖b‖ ^ 2 :=
      @norm_add_sq ℂ _ _ _ _ a b
    rw [← map_add, hI, hI a, hI b] at h1
    linarith
  have hsq : ∀ x y : E, ((inner ℂ (I x) (Complex.I • I y)).re) ^ 2
      = ((inner ℂ (I x) (I (Complex.I • y))).re) ^ 2 := by
    intro x y
    have h := hH x y
    rw [hre x x, hre y y, hre x y] at h
    rw [hre x]
    linarith
  have h3 : ∀ y w : E, ((inner ℂ w (Complex.I • I y)).re) ^ 2
      = ((inner ℂ w (I (Complex.I • y))).re) ^ 2 := by
    intro y w
    obtain ⟨x, rfl⟩ := hbij.2 w
    exact hsq x y
  have key : ∀ u v : E, (∀ w : E, ((inner ℂ w u).re) ^ 2 = ((inner ℂ w v).re) ^ 2) →
      v = u ∨ v = -u := by
    intro u v h
    have hp := h u
    have hq := h v
    have hs : (inner ℂ v u).re = (inner ℂ u v).re := inner_re_symm (𝕜 := ℂ) v u
    rw [hn, ← hs] at hp
    rw [hn] at hq
    have hAB : ‖u‖ ^ 2 = ‖v‖ ^ 2 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    have hsub : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * (inner ℂ v u).re + ‖u‖ ^ 2 :=
      @norm_sub_sq ℂ _ _ _ _ v u
    have hadd : ‖v + u‖ ^ 2 = ‖v‖ ^ 2 + 2 * (inner ℂ v u).re + ‖u‖ ^ 2 :=
      @norm_add_sq ℂ _ _ _ _ v u
    have hprod : ‖v - u‖ ^ 2 * ‖v + u‖ ^ 2 = 0 := by
      rw [hsub, hadd]
      linear_combination (-4) * hq + (‖u‖ ^ 2 + 3 * ‖v‖ ^ 2) * hAB
    rcases mul_eq_zero.mp hprod with h0 | h0
    · left
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))
    · right
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))
  have hpt : ∀ y : E, I (Complex.I • y) = Complex.I • I y ∨
      I (Complex.I • y) = -(Complex.I • I y) := fun y => key _ _ (h3 y)
  have hglob : (∀ y : E, I (Complex.I • y) = Complex.I • I y) ∨
      (∀ y : E, I (Complex.I • y) = -(Complex.I • I y)) := by
    by_contra hc
    rw [not_or, not_forall, not_forall] at hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
    have ha' := (hpt a).resolve_left ha
    have hb' := (hpt b).resolve_right hb
    rcases hpt (a + b) with h | h
    · rw [smul_add, map_add, map_add, smul_add, ha', hb', add_left_inj] at h
      exact ha (ha'.trans h)
    · rw [smul_add, map_add, map_add, smul_add, ha', hb', neg_add, add_right_inj] at h
      exact hb (hb'.trans h)
  have hr : ∀ (r : ℝ) (x : E), I ((r : ℂ) • x) = (r : ℂ) • I x := by
    intro r x
    rw [Complex.coe_smul, Complex.coe_smul]
    exact map_smul I r x
  have hz : ∀ (z : ℂ) (x : E), z • x = (z.re : ℂ) • x + (z.im : ℂ) • (Complex.I • x) := by
    intro z x
    rw [← mul_smul, ← add_smul, Complex.re_add_im]
  rcases hglob with hg | hg
  · left
    intro z x
    rw [hz z x, hz z (I x), map_add, hr, hr, hg]
  · right
    intro z x
    have hc : (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hz z x, hc, sub_smul, mul_smul, map_add, hr, hr, hg, smul_neg, sub_eq_add_neg]
