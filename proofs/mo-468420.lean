import OMAStatements.S_mo_468420
import Mathlib

/-!
Simultaneous Dirichlet approximation by pigeonhole. With N = ceil (2 pi / delta), split the
fractional parts of s * omega i / (2 pi) into N boxes; among s = 0, ..., N ^ n two times share
all boxes, and their difference t works with z the difference of the floors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468420.main := by
  intro n ω δ hδ
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈2 * Real.pi / δ⌉₊ := ⟨_, rfl⟩
  rw [← hN]
  have hpi := Real.pi_pos
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hpos : 0 < 2 * Real.pi / δ := by positivity
  have hNle : 2 * Real.pi / δ ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le hpos hNle
  have hNδ : 2 * Real.pi / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hδ] at hNle
    rw [div_le_iff₀ hNpos]
    linarith [mul_comm δ (N : ℝ)]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → Fin n → ℝ,
      ∀ s i, θ s i = Int.fract ((s : ℝ) * ω i / (2 * Real.pi)) := ⟨_, fun _ _ => rfl⟩
  have hθ0 : ∀ s i, 0 ≤ θ s i := by
    intro s i; rw [hθ]; exact Int.fract_nonneg _
  have hθ1 : ∀ s i, θ s i < 1 := by
    intro s i; rw [hθ]; exact Int.fract_lt_one _
  have he : ∀ s i, 2 * Real.pi * θ s i
      = (s : ℝ) * ω i - 2 * Real.pi * (⌊(s : ℝ) * ω i / (2 * Real.pi)⌋ : ℝ) := by
    intro s i
    rw [hθ, ← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ h2pi.ne']
  have hb : ∀ s i, ⌊(N : ℝ) * θ s i⌋₊ < N := by
    intro s i
    rw [Nat.floor_lt (mul_nonneg hNpos.le (hθ0 s i))]
    have h1 : (N : ℝ) * θ s i < N * 1 := mul_lt_mul_of_pos_left (hθ1 s i) hNpos
    linarith
  obtain ⟨f, hf⟩ : ∃ f : Fin (N ^ n + 1) → Fin n → Fin N,
      ∀ s i, ((f s i : ℕ)) = ⌊(N : ℝ) * θ s i⌋₊ := ⟨fun s i => ⟨_, hb s i⟩, fun _ _ => rfl⟩
  have hcard0 : Fintype.card (Fin n → Fin N) = N ^ n := by simp
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    rw [hcard0, Fintype.card_fin]
    exact Nat.lt_succ_self _
  have key : ∀ a b : Fin (N ^ n + 1), (a : ℕ) < b → f a = f b →
      ∃ t : ℕ, 0 < t ∧ t ≤ N ^ n ∧
        ∀ i, ∃ z : ℤ, |(t : ℝ) * ω i - 2 * Real.pi * z| < δ := by
    intro a b hlt hfab
    have hbl := b.isLt
    refine ⟨(b : ℕ) - a, by omega, by omega, ?_⟩
    intro i
    refine ⟨⌊((b : ℕ) : ℝ) * ω i / (2 * Real.pi)⌋ - ⌊((a : ℕ) : ℝ) * ω i / (2 * Real.pi)⌋, ?_⟩
    have hv : ⌊(N : ℝ) * θ a i⌋₊ = ⌊(N : ℝ) * θ b i⌋₊ := by
      rw [← hf, ← hf, hfab]
    have h1 := Nat.floor_le (mul_nonneg hNpos.le (hθ0 a i))
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * θ a i)
    have h3 := Nat.floor_le (mul_nonneg hNpos.le (hθ0 b i))
    have h4 := Nat.lt_floor_add_one ((N : ℝ) * θ b i)
    rw [hv] at h1 h2
    have hd : θ b i - θ a i < 1 / N := by
      rw [lt_div_iff₀ hNpos]; linarith
    have hd' : θ a i - θ b i < 1 / N := by
      rw [lt_div_iff₀ hNpos]; linarith
    have k1 := mul_lt_mul_of_pos_left hd h2pi
    have k2 := mul_lt_mul_of_pos_left hd' h2pi
    rw [mul_one_div] at k1 k2
    have ea := he a i
    have eb := he b i
    rw [Nat.cast_sub hlt.le, Int.cast_sub]
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hab' with h | h
  · exact key a b h hfab
  · exact key b a h hfab.symm
