import OMAStatements.S_mo_75325
import Mathlib

/-!
Choose a shortest element of each fiber by minimizing its natural length.
Translate pairs by the inverse of the first kernel factor.
-/

open OMA.S_mo_75325 in
theorem OMA.solution : type_of% @OMA.S_mo_75325.main := by
  classical
  intro G Q _ _ π hp L hz hi ht
  have ex (a : Q) : ∃ x, π x = a ∧ ∀ y, π y = a → L x ≤ L y := by
    have h : ∃ n, ∃ x, π x = a ∧ L x = n := by
      obtain ⟨x,hx⟩ := hp a
      exact ⟨_,x,hx,rfl⟩
    obtain ⟨x,hx,he⟩ := Nat.find_spec h
    exact ⟨x,hx,fun y hy => he.le.trans (Nat.find_min' h ⟨y,hy,rfl⟩)⟩
  choose s hs hmin using ex
  have aux (a b : Q) (u v : G) (hu : π u = 1) (hv : π v = 1)
      (R : G → G → Prop) (hr : ∀ k, π k = 1 → ∀ x y, R (k * x) (k * y) ↔ R x y) :
      R (u * s a) (v * s b) ↔ u⁻¹ * v ∈ labels π s R a b := by
    simpa [labels,hu,hv,mul_assoc] using
      (hr u⁻¹ (by simp [hu]) (u * s a) (v * s b)).symm
  refine ⟨s,hs,fun g => hmin _ g rfl,?_,?_,?_,?_,?_⟩
  · intro R hr
    refine ⟨?_,fun a b u v hu hv => aux a b u v hu hv R hr⟩
    intro a b
    constructor
    · rintro ⟨x,y,rfl,rfl,h⟩
      exact ⟨_,(aux _ _ (x * (s (π x))⁻¹) (y * (s (π y))⁻¹)
        (by simp [hs]) (by simp [hs]) R hr).mp (by simpa using h)⟩
    · rintro ⟨k,hk,h⟩
      exact ⟨_,_,hs a,by rw [map_mul,hk,one_mul,hs],h⟩
  · intro a b
    rw [lee,hz]
    constructor
    · intro h
      have e := congrArg π h
      rw [hs, map_one] at e
      exact (inv_mul_eq_one.mp e)
    · rintro rfl
      rw [inv_mul_cancel]
      exact (hz _).mp (Nat.eq_zero_of_le_zero ((hmin 1 1 (map_one π)).trans
        ((hz 1).mpr rfl).le))
  · have h (a b : Q) : lee L s a b ≤ lee L s b a :=
      (hmin _ (s (b⁻¹ * a))⁻¹ (by simp [hs])).trans (hi _).le
    exact fun a b => le_antisymm (h a b) (h b a)
  · intro a b c
    exact (hmin _ (s (a⁻¹ * b) * s (b⁻¹ * c)) (by simp [hs,mul_assoc])).trans (ht _ _)
  · intro t h hm
    funext a b
    exact le_antisymm (by simpa [hs,lee] using hm (s (a⁻¹ * b))) (hmin _ _ (h _))
