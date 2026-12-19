import OMAStatements.S_mo_82224
import Mathlib

/-!
Count each chart separately using projection on the free coordinate.
The last two charts change when the coefficient reduces to zero.
-/

open OMA.S_mo_82224 in
theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨⟨hn, ?_⟩, ?_, ⟨0,0,1,by simp⟩, ?_⟩
  · intro x y z
    rw [mul_left_comm x, mul_right_inj' hn]
  · rintro ⟨x,y,z,h,_,rfl,rfl,hz⟩
    simp [hn] at hz
    simp [hz] at h
  · intro r _ K _ _ _ hK
    have graph (a : K) : Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = p^r := by
      refine Eq.trans (Nat.card_congr ?_) hK
      exact ⟨fun q => q.val.2, fun z => ⟨(a*z^2,z),rfl⟩,
        fun q => Subtype.ext (Prod.ext q.property.symm rfl), fun _ => rfl⟩
    have he : IsEmpty {_pt : Unit // (1:K) = 0} := ⟨fun z => one_ne_zero z.property⟩
    have hu : Unique {z : K // 1 * z ^ 2 = 0} :=
      ⟨⟨⟨0,by simp⟩⟩,fun z => Subtype.ext (show z.val = 0 by simpa using z.property)⟩
    have hz : Nat.card {z : K // 0 * z ^ 2 = 0} = p^r := by
      refine Eq.trans (Nat.card_congr ?_) hK
      exact ⟨Subtype.val, fun z => ⟨z,by simp⟩, fun _ => rfl, fun _ => rfl⟩
    have ht : Unique {_pt : Unit // (0:K) = 0} :=
      ⟨⟨⟨(),rfl⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    have h1 : Nat.card {z : K // 1 * z ^ 2 = 0} = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have h2 : Nat.card {_pt : Unit // (0:K) = 0} = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [CharP.cast_eq_zero K p]
    have hpos := pow_pos hp.pos r
    unfold points poleSum
    rw [Nat.card_sum, Nat.card_sum, graph, h1,
      Nat.card_of_isEmpty, Nat.card_sum, Nat.card_sum, graph, hz,
      h2, one_pow]
    refine ⟨by omega, by omega, by omega, rfl⟩
