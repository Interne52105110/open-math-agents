import OMAStatements.S_mo_266307
import Mathlib

/-!
After choosing a square root of the first coordinate, complete both squares.
The two linear factors have nonzero product, so either can serve as parameter.
-/

open OMA.S_mo_266307 in
theorem OMA.solution : type_of% @OMA.S_mo_266307.main := by
  intro K _ _ _ D E F hex
  have forward : parametrization D E F '' source D E F ⊆ chart D E F := by
    rintro _ ⟨⟨s,v,t⟩, ⟨hs,hd,ht⟩, rfl⟩
    refine ⟨pow_ne_zero _ hs, hd, ?_⟩
    dsimp [disc]
    field_simp
    ring
  refine ⟨Set.Subset.antisymm forward ?_, ?_⟩
  · rintro ⟨u,v,x,y⟩ ⟨hu,hd,h⟩
    obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
    have hs : s ≠ 0 := by
      intro he
      simp [he] at hu
    let a := valAt D (s^2) v
    let b := valAt E (s^2) v
    let t := x + a + s * (y - b / s^2)
    let w := x + a - s * (y - b / s^2)
    change x^2 - s^2*y^2 + 2*a*x + 2*b*y + valAt F (s^2) v = 0 at h
    have hw : w * t = disc D E F (s^2) v / s^2 := by
      unfold w t a b disc
      dsimp [a,b] at h
      field_simp
      linear_combination s^2 * h
    have ht : t ≠ 0 := by
      intro he
      rw [he, mul_zero] at hw
      exact div_ne_zero hd hu hw.symm
    refine ⟨(s,v,t), ⟨hs,hd,ht⟩, ?_⟩
    unfold parametrization
    dsimp only
    rw [← hw, mul_div_cancel_right₀ _ ht]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · dsimp [w,t,a]
      ring
    · dsimp [w,t,b]
      field_simp
      ring
  · obtain ⟨u,v,hu,hd⟩ := hex
    obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u zero_lt_two
    exact ⟨_, forward ⟨(s,v,1), ⟨fun h => hu (by simp [h]),hd,one_ne_zero⟩,rfl⟩⟩
