import OMAStatements.S_mo_162415
import Mathlib

/-!
Multiply inverses in the component monoid and transport initiality by adjunction.
Use the multiplicative monoid of integers with two distinct signs as units.
-/

open OMA.S_mo_162415 in
theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ⟨fun x => ⟨R.pi0Map x.val, x.property⟩, fun _ => rfl⟩,
      id, id, fun _ => rfl, fun _ => rfl⟩
    · rw [R.pi0Map_one]
      exact ⟨R.Pi0.one, R.Pi0.one_mul _⟩
    · intro x y
      obtain ⟨a, ha⟩ := x.property
      obtain ⟨b, hb⟩ := y.property
      rw [R.pi0Map_mul]
      refine ⟨R.Pi0.mul a b, ?_⟩
      rw [R.Pi0.mul_assoc, ← R.Pi0.mul_assoc _ a b, R.Pi0.mul_comm _ a,
        R.Pi0.mul_assoc a, hb, R.Pi0.mul_comm a, R.Pi0.one_mul, ha]
  · intro A R k hk
    have h : IsTrivialHom (A.CAlgHom (A.F (A.sphere k)) R) := by
      rw [A.F_neg_initial k hk]
      exact A.S0_initial R
    obtain ⟨⟨f, _⟩, u⟩ := h
    refine ⟨⟨A.adjFwd _ _ f, trivial⟩, fun x y => ?_⟩
    exact (A.adj_right _ _ x).symm.trans
      ((congrArg (A.adjFwd _ _) (u (A.adjBwd _ _ x) (A.adjBwd _ _ y))).trans
        (A.adj_right _ _ y))
  · let M : OMA.S_mo_162415.CommMonoid :=
      ⟨ℤ, 1, (· * ·), mul_assoc, mul_comm, one_mul⟩
    let R : RingSpectrumData := ⟨M, M, id, rfl, fun _ _ => rfl, fun _ => Bool⟩
    refine ⟨R, ⟨false, true, by decide⟩,
      ⟨⟨(1 : ℤ), (1 : ℤ), rfl⟩, ⟨(-1 : ℤ), (-1 : ℤ), show (-1 : ℤ) * -1 = 1 by decide⟩, ?_⟩, (0 : ℤ), ?_⟩
    · intro h
      have e : (1 : ℤ) = -1 := congrArg Subtype.val h
      omega
    · rintro ⟨y, hy⟩
      change (0 : ℤ) * y = 1 at hy
      exact zero_ne_one ((zero_mul _).symm.trans hy)
