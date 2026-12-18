import OMAStatements.S_mo_214827
import Mathlib

/-!
Use the two chart equations and cancel inverse powers in each monomial.
The finitely supported part splits by filtering the indices at zero.
-/

open OMA.S_mo_214827 in
theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    simp only [incidence, mul_one]
    constructor
    · constructor
      · rintro ⟨_, h, g⟩
        exact ⟨h, by rw [← h, g]⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, rfl, rfl⟩
    · constructor
      · rintro ⟨_, h, g⟩
        exact ⟨by linear_combination -g, by rw [g, sub_add_cancel, h]⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, rfl, by ring⟩
  · intro R _ u v t h hh huv
    refine ⟨by linear_combination hh, ?_, ?_, ?_⟩
    · intro k hk
      exact ⟨huv, by linear_combination u * hk,
        by linear_combination k * huv + (t-2) * hk⟩
    · intro k hk
      exact ⟨huv, by linear_combination -k * huv - t * hk,
        by linear_combination -v * hk⟩
    · rintro a b c d ⟨_, ha, hb⟩ ⟨_, hc, hd⟩
      linear_combination h*d*ha - h*b*hc - h*c*hb + h*a*hd - (a*d-b*c)*hh
  · intro R _ u v t s r hi hsr c
    let A := Subring.closure ({u,s} : Set R)
    let B := Subring.closure ({v,r} : Set R)
    have hu : u ∈ A := Subring.subset_closure (by simp)
    have hs : s ∈ A := Subring.subset_closure (by simp)
    have hv : v ∈ B := Subring.subset_closure (by simp)
    have hr : r ∈ B := Subring.subset_closure (by simp)
    have hub : u ∈ B := by
      have he : u = (v*r+2)*r := by
        linear_combination -r * hi.2.1 - r^2 * hi.2.2 - (u + (t-2)*r) * hsr
      rw [he]
      exact B.mul_mem (B.add_mem (B.mul_mem hv hr) (by simp)) hr
    unfold chart Finsupp.sum
    induction c.support using Finset.induction_on with
    | empty => exact ⟨0, A.zero_mem, 0, B.zero_mem, by simp⟩
    | @insert n l hn ih =>
      obtain ⟨x, hx, y, hy, he⟩ := ih
      rw [Finset.sum_insert hn, he]
      dsimp only
      rw [mul_assoc (_ * u ^ n.1)]
      rcases le_total n.2.2 n.2.1 with h | h
      · have hp : s^n.2.1 * r^n.2.2 = s^(n.2.1-n.2.2) := by
          calc
            _ = s^(n.2.1-n.2.2) * (s*r)^n.2.2 := by
              rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
            _ = _ := by rw [hsr, one_pow, mul_one]
        rw [hp]
        exact ⟨_, A.add_mem (A.mul_mem (A.mul_mem (show (c n : R) ∈ A by simp)
          (A.pow_mem hu n.1)) (A.pow_mem hs (n.2.1-n.2.2))) hx, y, hy, by ring⟩
      · have hp : s^n.2.1 * r^n.2.2 = r^(n.2.2-n.2.1) := by
          calc
            _ = (s*r)^n.2.1 * r^(n.2.2-n.2.1) := by
              rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
            _ = _ := by rw [hsr, one_pow, one_mul]
        rw [hp]
        exact ⟨x, hx, _, B.sub_mem hy (B.mul_mem (B.mul_mem (show (c n : R) ∈ B by simp)
          (B.pow_mem hub n.1)) (B.pow_mem hr (n.2.2-n.2.1))), by ring⟩
  · intro R _ _ a b
    have h : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
    simp [incidence, h]
  · refine ⟨Finsupp.single 0 1, ?_, by simp⟩
    intro i hi
    simp [ne_of_gt hi]
  · intro f
    refine ⟨f.filter (0 ≤ ·), -(f.filter (· < 0)), ?_, ?_, ?_⟩
    · intro i hi
      simp [not_le.mpr hi]
    · intro i hi
      simp [not_lt.mpr hi]
    · ext i
      rcases lt_or_ge i 0 with h | h
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mpr h]
  · intro x y hx hy he
    obtain rfl := sub_eq_zero.mp he
    suffices h : x = 0 from ⟨h,h⟩
    ext i
    exact (lt_or_ge i 0).elim (hx i) (hy i)