import OMAStatements.S_mo_371893
import Mathlib

/-!
An involution fixes the sum of a vector and its image. For quaternions
use multiplicativity and positivity of the norm to exclude zero divisors.
The last assertions transport fixed points through a bijection.
-/

open OMA.S_mo_371893 in
theorem OMA.solution : type_of% @OMA.S_mo_371893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ V _ act one mul add free hv
    have neg : ∀ g : G, g*g = 1 → g ≠ 1 → ∀ v, act g v = -v := by
      intro g hg ne v
      apply eq_neg_of_add_eq_zero_left
      refine (free g (act g v + v) ?_).resolve_left ne
      rw [add, ← mul, hg, one, add_comm]
    have unique : ∀ g h : G, g*g = 1 → g ≠ 1 → h*h = 1 → h ≠ 1 → g = h := by
      intro g h hg ng hh nh
      obtain ⟨v,hv⟩ := hv
      have e : g*h = 1 := (free (g*h) v (by rw [mul, neg h hh nh, neg g hg ng, neg_neg])).resolve_right hv
      exact mul_right_cancel (e.trans hh.symm)
    refine ⟨neg, unique, ?_⟩
    intro g hg ng h
    refine unique _ _ ?_ ?_ hg ng
    · calc
        _ = h*(g*g)*h⁻¹ := by group
        _ = _ := by rw [hg, mul_one, mul_inv_cancel]
    · intro e
      apply ng
      calc
        g = h⁻¹*(h*g*h⁻¹)*h := by group
        _ = 1 := by rw [e, mul_one, inv_mul_cancel]
  · intro K _ _ _
    have norm : ∀ p q : K × K × K × K, quatNorm (quatMul p q) = quatNorm p * quatNorm q := by
      intro p q
      dsimp [quatNorm, quatMul]
      ring
    have zero : ∀ p : K × K × K × K, quatNorm p = 0 → p = (0,0,0,0) := by
      rintro ⟨a,b,c,d⟩ h
      dsimp [quatNorm] at h
      simp only [Prod.mk.injEq]
      repeat' apply And.intro
      all_goals exact mul_self_eq_zero.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
    have zd : ∀ p q : K × K × K × K, quatMul p q = (0,0,0,0) →
        p = (0,0,0,0) ∨ q = (0,0,0,0) := by
      intro p q h
      have e := norm p q
      rw [h] at e
      have t : quatNorm p * quatNorm q = 0 := e.symm.trans (by simp [quatNorm])
      exact (mul_eq_zero.mp t).imp (zero p) (zero q)
    refine ⟨?_, norm, ?_, ?_⟩
    · intro p q r
      simp only [quatMul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨a,b,c,d⟩ x h
      have t : quatMul (a-1,b,c,d) x = (0,0,0,0) := by
        calc
          _ = quatMul (a,b,c,d) x - x := by
            ext <;> dsimp [quatMul] <;> ring
          _ = _ := by rw [h]; exact sub_self _
      rcases zd _ _ t with e | e
      · left
        simpa [sub_eq_zero] using e
      · exact Or.inr e
    · rintro ⟨a,b,c,d⟩ h ne
      have t : quatMul (a-1,b,c,d) (a+1,b,c,d) = (0,0,0,0) := by
        calc
          _ = quatMul (a,b,c,d) (a,b,c,d) - (1,0,0,0) := by
            ext <;> dsimp [quatMul] <;> ring
          _ = _ := by rw [h]; exact sub_self _
      rcases zd _ _ t with e | e
      · exact (ne (by simpa [sub_eq_zero] using e)).elim
      · simpa [eq_neg_iff_add_eq_zero] using e
  · intro X f i g l r
    have inj := Function.LeftInverse.injective (show Function.LeftInverse i f from l)
    dsimp only
    have e : ∀ x, f (g (i (f x))) = f x ↔ g x = x := by
      intro x
      rw [l, inj.eq_iff]
    have t : ∀ y, f (g (i y)) ≠ y → g (i y) ≠ i y :=
      fun y h k => h ((congrArg f k).trans (r y))
    refine ⟨e, ⟨?_, fun h x k => h (f x) ((e x).mpr k)⟩, t⟩
    intro h y k
    exact h (i y) (inj (k.trans (r y).symm))
