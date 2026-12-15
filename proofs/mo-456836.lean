import OMAStatements.S_mo_456836
import Mathlib

/-!
Expand the determinant and linking forms. Compose signed square witnesses
using the given inverse. For the obstruction reduce squares modulo five.
-/

open OMA.S_mo_456836 in
theorem OMA.solution : type_of% @OMA.S_mo_456836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A k x y
    constructor <;> dsimp [det2, handleSlide12, linkingNum2] <;> ring
  · intro m e x y h
    dsimp [det2, blowUp1, linkingNum2]
    exact ⟨by ring, by linear_combination m * h, by ring, by linear_combination x*y * h⟩
  · intro p a b h
    rcases h with h | h | h | h
    · refine ⟨b, Or.inl ?_⟩
      rw [show a*b-b*b = (a-b)*b by ring, Int.mul_emod, h, zero_mul, Int.zero_emod]
    · refine ⟨b, Or.inr ?_⟩
      rw [show a*b+b*b = (a+b)*b by ring, Int.mul_emod, h, zero_mul, Int.zero_emod]
    · exact ⟨1, Or.inl (by rw [one_mul]; exact h)⟩
    · exact ⟨1, Or.inr (by rw [one_mul]; exact h)⟩
  · intro p a b c u
    refine ⟨⟨a, Or.inl (by simp)⟩, ?_, ?_⟩
    · rintro ⟨k,h⟩
      exact ⟨k, by rw [mul_comm b]; exact h⟩
    · rintro hu ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x*y*u, ?_⟩
      rw [← Int.dvd_iff_emod_eq_zero] at hu
      obtain ⟨d,hd⟩ := hu
      have aux : ∀ X Y : ℤ, (a*b-X)%p = 0 → (b*c-Y)%p = 0 →
          (a*c-X*Y*u^2)%p = 0 := by
        intro X Y h k
        rw [← Int.dvd_iff_emod_eq_zero] at h k ⊢
        obtain ⟨s,hs⟩ := h
        obtain ⟨t,ht⟩ := k
        refine ⟨(s*b*c+X*t)*u^2-a*c*d*(b*u+1), ?_⟩
        linear_combination b*c*u^2 * hs + X*u^2 * ht - a*c*(b*u+1) * hd
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left
        convert aux (x*x) (y*y) hx hy using 2; ring
      · right
        convert aux (x*x) (-(y*y)) hx (by rwa [sub_neg_eq_add]) using 2; ring
      · right
        convert aux (-(x*x)) (y*y) (by rwa [sub_neg_eq_add]) hy using 2; ring
      · left
        convert aux (-(x*x)) (-(y*y)) (by rwa [sub_neg_eq_add])
          (by rwa [sub_neg_eq_add]) using 2; ring
  · refine ⟨⟨3, by decide⟩, by unfold lensHomeoEquiv; decide, rfl, ?_⟩
    intro x y
    rw [← Int.dvd_iff_emod_eq_zero]
    exact ⟨x*y, by dsimp [linkingNum2, chain2]; ring⟩
  · refine ⟨rfl, ?_⟩
    rintro ⟨k,h⟩
    have e : k*k % 5 = (k%5)*(k%5)%5 := Int.mul_emod _ _ _
    have lo := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    generalize k % 5 = r at e lo hi
    interval_cases r <;> norm_num at e <;> omega
