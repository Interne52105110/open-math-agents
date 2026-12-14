import OMAStatements.S_mo_312788
import Mathlib

/-!
Expand the quadratic expression by biadditivity and use the coboundary
identities to collect multiples of four. The examples use a hyperbolic
plane, a rank-one odd form, and a complex with differential twice the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312788.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E _ _ _ _ _ f g h i l r s t m u v a b c d e
      hf hg hl hr hm ha hb hc P
    have four (z : D) : 4 • z = z + z + (z + z) := by abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨y,hy,hy'⟩
      refine ⟨u x y + e y y, ?_⟩
      simp only [P, map_add, hm, hy, two_smul, AddMonoidHom.add_apply, hc x y hy']
      abel
    · rintro x y ⟨z,hz,_⟩
      refine ⟨-(2 • a x y), m y x + m y y + c y z + c y (g y) + d z y, ?_⟩
      simp only [P, four, two_smul, map_add, map_neg, AddMonoidHom.add_apply, ha, hz]
      abel
    · rintro x z ⟨y,hy,hy'⟩
      refine ⟨l z x + r x z + l z (f z) + 2 • b z y, s z y, ?_⟩
      simp only [P, four, two_smul, map_add, AddMonoidHom.add_apply, hl, hr, hb z y hy',
        hf, hy, map_zero, add_zero, sub_zero]
      abel
    · rintro x ⟨y,hy,_⟩
      exact ⟨c x y, by simp [P, hy, two_smul]⟩
    · intro x y hx hy
      simp [P, ha, hx, hy, two_smul]
      abel
  · intro B C D _ _ _ g h m c ev n he hn hw x hx q
    obtain ⟨z,w,hw'⟩ := hw x hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨t,rfl⟩ := hn
    have even : q = 2 * ((ev w + ev (m x t) + ev (c x y) : ℤ) : ZMod 4) := by
      unfold q
      rw [sub_eq_iff_eq_add.mp hw', hy]
      simp only [two_smul, map_add, he, Int.cast_add, Int.cast_zero]
      ring
    rw [even]
    exact (by decide : ∀ a : ZMod 4,
      ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) (2 * a) = 0 ∧
        ∃ k : ZMod 2, 2 * a = 2 * (k.val : ZMod 4)) _
  · let m : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ :=
      { toFun := fun x =>
          { toFun := fun y => x.1 * y.2 + x.2 * y.1
            map_zero' := by simp
            map_add' := by intros; simp; ring }
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp; ring }
    refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, 0, 0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0, 0, 0, 0, 0,
      AddMonoidHom.id ℤ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (1,0), (0,1), ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro x y
      simp [m]
      ring
    · simp
    · simp
    · simp
    · simp
    · intro x
      change ((x.1 * x.2 + x.2 * x.1 : ℤ) : ZMod 2) = 0
      rw [mul_comm x.2, ← two_mul, Int.cast_mul, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul]
    · decide +kernel
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, AddMonoidHom.mul, AddMonoidHom.id ℤ,
      1, 1, ?_, ?_, ?_⟩
    · intro x
      change ((x * x : ℤ) : ZMod 2) = ((x * 1 : ℤ) : ZMod 2)
      rw [mul_one, Int.cast_mul]
      exact (by decide : ∀ t : ZMod 2, t * t = t) _
    · decide
    · decide
  · refine ⟨ℤ, ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 0, 2 • AddMonoidHom.id ℤ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      AddMonoidHom.mul, AddMonoidHom.mul, 0, AddMonoidHom.id ℤ,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 1, ⟨1, rfl, rfl⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro x y
      simp [two_smul]
      ring
    · simp
    · simp
    · simp
    · simp
    · decide
