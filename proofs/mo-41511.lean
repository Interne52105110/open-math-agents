import OMAStatements.S_mo_41511
import Mathlib

/-!
The ideal squares to (2), and a generator would have norm two.
Units have real part ±1, whereas a square cannot have real part two modulo four.
-/

open OMA.S_mo_41511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41511.main) := by
  intro h
  let a : R := ⟨1, 1⟩
  have hs : Ideal.span ({(2 : R)} : Set R) = primeAboveTwo ^ 2 := by
    rw [sq]
    apply le_antisymm
    · have h2 : (2 : R) ∈ primeAboveTwo := Ideal.subset_span (by simp)
      have ha : a ∈ primeAboveTwo := Ideal.subset_span (by simp [a])
      rw [Ideal.span_singleton_le_iff_mem]
      have he : (2 : R) = 2 * a - a * a - 2 * 2 := by decide
      rw [he]
      exact sub_mem (sub_mem (Ideal.mul_mem_mul h2 ha) (Ideal.mul_mem_mul ha ha))
        (Ideal.mul_mem_mul h2 h2)
    · unfold primeAboveTwo
      rw [Ideal.span_mul_span', Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      change x * y ∈ Ideal.span ({(2 : R)} : Set R)
      rw [Ideal.mem_span_singleton]
      rcases hx with rfl | rfl
      · exact dvd_mul_right _ _
      rcases hy with rfl | rfl
      · exact dvd_mul_left _ _
      exact ⟨⟨-2, 1⟩, by decide⟩
  have hm (x : ℤ) : x * x % 4 = 0 ∨ x * x % 4 = 1 := by
    rw [Int.mul_emod]
    have hb := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
    have ht := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
    interval_cases x % 4 <;> decide
  have hn : ¬ primeAboveTwo.IsPrincipal := by
    rintro ⟨g, hg⟩
    change primeAboveTwo = Ideal.span {g} at hg
    rw [hg, sq, Ideal.span_singleton_mul_span_singleton] at hs
    have hd (x y : R) (hxy : Ideal.span {x} = Ideal.span {y}) : x.norm ∣ y.norm := by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
        (show y ∈ Ideal.span {x} from hxy.symm ▸ Ideal.subset_span (Set.mem_singleton y))
      exact ⟨z.norm, by rw [hz, Zsqrtd.norm_mul]⟩
    have e := Int.dvd_antisymm (Zsqrtd.norm_nonneg (by decide) (2 : R))
      (Zsqrtd.norm_nonneg (by decide) (g * g)) (hd _ _ hs) (hd _ _ hs.symm)
    rw [Zsqrtd.norm_mul, show (2 : R).norm = 4 by decide] at e
    have eg : g.norm = 2 := by nlinarith [Zsqrtd.norm_nonneg (by decide) g]
    rw [Zsqrtd.norm_def] at eg
    have hi : g.im = 0 := by
      by_contra hi
      rcases (show g.im ≤ -1 ∨ 1 ≤ g.im by omega) with h' | h' <;>
        nlinarith [sq_nonneg g.re]
    rw [hi] at eg
    have := hm g.re
    omega
  obtain ⟨u, x, y, he⟩ := h hn 2 hs
  have hu := (Zsqrtd.norm_eq_one_iff' (by decide) (u : R)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hu
  have hi : (u : R).im = 0 := by
    by_contra hi
    rcases (show (u : R).im ≤ -1 ∨ 1 ≤ (u : R).im by omega) with h' | h' <;>
      nlinarith [sq_nonneg (u : R).re]
  rw [hi] at hu
  have hr : (u : R).re = 1 ∨ (u : R).re = -1 := by
    by_contra hh
    push Not at hh
    rcases (show (u : R).re ≤ -2 ∨ (u : R).re = 0 ∨ 2 ≤ (u : R).re by omega) with h' | h' | h' <;>
      nlinarith
  have he' := congrArg Zsqrtd.re he
  norm_num [sq, Zsqrtd.re_mul] at he'
  have hx := hm x.re
  have hy := hm x.im
  have hlin : (u : R).re * 2 = x.re * x.re - 5 * (x.im * x.im) + 4 * y.re := by linarith
  omega
