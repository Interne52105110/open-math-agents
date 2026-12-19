import OMAStatements.S_mo_133135
import Mathlib

/-!
If some `A x0` were nonzero, the bilinear relations force `B` and `C` to vanish identically,
and then surjectivity onto the last two coordinates is impossible. So `A = 0`, surjectivity onto
the first coordinate makes `a` a unit, `2 a t = 0` gives `t = 0`, and `a d = ±1` gives `d = ±1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hs hb hat hd
  have hA : ∀ x, A x = 0 := by
    intro x0
    by_contra h0
    have hB : ∀ y, B y = 0 := by
      intro y
      have h1 := (hb x0 y).1
      have h2 := (hb x0 x0).1
      have hBx0 : B x0 = 0 := by
        have h3 : A x0 * B x0 = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left h0
      rw [hBx0, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left h0
    have hC : ∀ y, C y = 0 := by
      intro y
      have h1 := (hb x0 y).2
      have h2 := (hb x0 x0).2
      have hCx0 : C x0 = 0 := by
        have h3 : A x0 * C x0 = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left h0
      rw [hCx0, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left h0
    obtain ⟨n, x, -, h1, h2⟩ := hs 0 1 0
    rw [hB, add_zero] at h1
    rw [hC, add_zero] at h2
    obtain ⟨n', x', -, -, h3⟩ := hs 0 0 1
    rw [hC, add_zero] at h3
    have hn : n ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h1
      exact absurd h1 (by norm_num)
    have hc : c = 0 := (mul_eq_zero.mp h2).resolve_left hn
    rw [hc, mul_zero] at h3
    exact absurd h3 (by norm_num)
  obtain ⟨n, x, h1, -, -⟩ := hs 1 0 0
  rw [hA, add_zero] at h1
  have ha : a = 1 ∨ a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h1)
  have hat' : a * t = 0 := by linarith
  have ht : t = 0 := (mul_eq_zero.mp hat').resolve_left (by rcases ha with rfl | rfl <;> norm_num)
  refine ⟨hA, ha, ?_⟩
  rw [ht] at hd
  rcases ha with rfl | rfl <;> omega
