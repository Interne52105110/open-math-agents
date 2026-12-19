import OMAStatements.S_mo_326944
import Mathlib

/-!
Classify each circle coordinate by its sign and count the six possibilities. Two closed coordinate forms force a nonzero second component in the triple product.
-/

open OMA.S_mo_326944 in
theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  let a : OMA.S_mo_326944.Circle := ⟨1,0,by norm_num⟩
  let b : OMA.S_mo_326944.Circle := ⟨-1,0,by norm_num⟩
  have sign (x : OMA.S_mo_326944.Circle) (h : x.s = 0) : x = a ∨ x = b := by
    obtain ⟨c,s,hu⟩ := x
    change s = 0 at h
    subst s
    have hh : (c-1)*(c+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left
      have ec : c = 1 := by linarith
      subst c
      rfl
    · right
      have ec : c = -1 := by linarith
      subst c
      rfl
  have classify (x y z : OMA.S_mo_326944.Circle) (h : critical (x,y,z)) :
      (x = a ∨ x = b) ∧ (y = a ∨ y = b) ∧ (z = a ∨ z = b) := by
    have hz : z.s = 0 := h.elim (fun t => t.2.2) (fun t => t.2.2.2)
    have hc : z.c ≠ 0 := by nlinarith [z.unit]
    rcases h with h|h
    · exact (hc h.2.1).elim
    exact ⟨sign x ((mul_eq_zero.mp h.2.1).resolve_right hc),
      sign y ((mul_eq_zero.mp h.2.2.1).resolve_right hc), sign z hz⟩
  have hcrit : ∀ p, critical p → ¬central p ∧
      (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0 := by
    rintro ⟨x,y,z⟩ h
    rcases classify x y z h with ⟨rfl|rfl,rfl|rfl,rfl|rfl⟩ <;>
      simp [critical, central, a, b] at h ⊢ <;> norm_num
  have ab : a ≠ b := by
    intro h
    have he := congrArg OMA.S_mo_326944.Circle.c h
    norm_num [a,b] at he
  have sets (n : ℕ) : atIndex n =
      {p | (p = (b,b,b) ∧ n = 0) ∨ ((p = (a,b,b) ∨ p = (b,a,b)) ∧ n = 1) ∨
        ((p = (a,b,a) ∨ p = (b,a,a)) ∧ n = 2) ∨ (p = (b,b,a) ∧ n = 3)} := by
    apply Set.ext
    rintro ⟨x,y,z⟩
    constructor
    · rintro ⟨h,rfl⟩
      rcases classify x y z h with ⟨rfl|rfl,rfl|rfl,rfl|rfl⟩ <;>
        simp [critical, central, index, negCount, a, b] at h ⊢ <;> norm_num
    · rintro (⟨he,rfl⟩|⟨he|he,rfl⟩|⟨he|he,rfl⟩|⟨he,rfl⟩) <;>
        rw [he] <;> norm_num [atIndex, critical, central, index, negCount, a, b]
  have h0 : (atIndex 0).ncard = 1 := by
    rw [sets]
    have he : ({(b,b,b)} : Set Point).ncard = 1 := by simp
    convert he using 2
    ext p
    simp
  have h1 : (atIndex 1).ncard = 2 := by
    rw [sets]
    have he : ({(a,b,b),(b,a,b)} : Set Point).ncard = 2 := by exact Set.ncard_pair (by simp [ab])
    convert he using 2
    ext p
    simp
  have h2 : (atIndex 2).ncard = 2 := by
    rw [sets]
    have he : ({(a,b,a),(b,a,a)} : Set Point).ncard = 2 := by exact Set.ncard_pair (by simp [ab])
    convert he using 2
    ext p
    simp
  have h3 : (atIndex 3).ncard = 1 := by
    rw [sets]
    have he : ({(b,b,a)} : Set Point).ncard = 1 := by simp
    convert he using 2
    ext p
    simp
  refine ⟨hcrit,h0,h1,h2,h3,by intros; omega,?_⟩
  intro A B _ f g m₂ m₃ U W hg hf hk hm ht
  obtain ⟨x,hx⟩ := hf (1,0,0) rfl
  obtain ⟨y,hy⟩ := hf (0,1,0) rfl
  have xx : m₂ x x = 0 := by
    apply hk _ (0,0,-(U x x).2.2)
    have h := eq_sub_of_add_eq (hm x x)
    rw [h,hx]
    ext <;> simp [wedge,d]
  have xy : m₂ x y = 0 := by
    apply hk _ (0,0,1-(U x y).2.2)
    have h := eq_sub_of_add_eq (hm x y)
    rw [h,hx,hy]
    ext <;> simp [wedge,d]
  have h := congrArg Prod.fst (hm x y)
  rw [xy,hg,hx,hy] at h
  refine ⟨x,y,?_⟩
  intro he
  have t := congrArg (fun v : Forms => v.2.1) (ht x x y xx xy)
  rw [he,hg,hx,hy] at t
  norm_num [wedge,d] at h t
  linarith
