import OMAStatements.S_mo_57919
import Mathlib

/-!
Double the second coordinate to descend to the quotient. Every automorphism upstairs
is diagonal with signs as entries, incompatible with the prescribed order-five points.
-/

open OMA.S_mo_57919 in
theorem OMA.solution : type_of% @OMA.S_mo_57919.main := by
  intro A B _ _ P Q hP hQ ea eb fa fb ab ba
  constructor
  · let f : A × B →+ A × B :=
      { toFun := fun x => (x.1, (2 : ℤ) • x.2)
        map_zero' := by simp
        map_add' := by intro x y; simp [smul_add] }
    have h : kerP P Q ≤ (kerP' P Q).comap f := by
      rintro _ ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      change (k • P, (2 : ℤ) • -(k • Q)) = _
      rw [smul_neg, smul_comm (2 : ℤ) k]
    refine ⟨QuotientAddGroup.map _ _ f h, ?_, fun _ _ => rfl⟩
    intro x
    rw [QuotientAddGroup.map_mk]
    simp [f]
  · rintro ⟨e, he⟩
    have diag (u : (A × B) ≃+ (A × B)) :
        ∃ a b : ℤ, ∀ x y, u (x,y) = (a • x, b • y) := by
      let l := u.toAddMonoidHom.comp (AddMonoidHom.inl A B)
      let r := u.toAddMonoidHom.comp (AddMonoidHom.inr A B)
      obtain ⟨a, ha⟩ := ea ((AddMonoidHom.fst A B).comp l)
      obtain ⟨b, hb⟩ := eb ((AddMonoidHom.snd A B).comp r)
      refine ⟨a, b, fun x y => ?_⟩
      have hl : u (x,0) = (a • x,0) :=
        Prod.ext (ha x) (ab ((AddMonoidHom.snd A B).comp l) x)
      have hr : u (0,y) = (0,b • y) :=
        Prod.ext (ba ((AddMonoidHom.fst A B).comp r) y) (hb y)
      simpa [hl, hr] using u.map_add (x,0) (0,y)
    obtain ⟨a,b,h⟩ := diag e
    obtain ⟨c,d,g⟩ := diag e.symm
    have inv (x : A) (y : B) : ((a*c) • x, (b*d) • y) = (x,y) := by
      simpa only [g, h, mul_smul] using e.apply_symm_apply (x,y)
    have ha : a*c - 1 = 0 := fa _ fun x => by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact congrArg Prod.fst (inv x 0)
    have hb : b*d - 1 = 0 := fb _ fun y => by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact congrArg Prod.snd (inv 0 y)
    obtain ⟨k,hk⟩ := he (P,-Q) ⟨1, by simp⟩
    rw [h, smul_neg, ← mul_smul] at hk
    have h₁ : 5 ∣ a - k := (hP _).mp (by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Prod.fst hk)
    have h₂ : 5 ∣ b - k*2 := (hQ _).mp (by
      rw [sub_smul, sub_eq_zero]
      exact neg_injective (congrArg Prod.snd hk))
    have := Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp ha)
    have := Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp hb)
    omega
