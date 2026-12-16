import OMAStatements.S_mo_260930
import Mathlib

/-!
Integer linear combinations of cycles realize the gcd by Bézout's identity.
Compatibility transports witnesses, and a degree map detects divisibility.
-/

open OMA.S_mo_260930 in
theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B R S _ _ _ _ P
    rintro ⟨z, hz⟩
    unfold IsUniversalZeroCycle at hz
    have e := P.compat z
    rw [hz, P.endMap_one] at e
    refine ⟨⟨P.indexN_pos, _, e⟩, fun h => ⟨P.pullPush z, ?_⟩⟩
    rw [h, Nat.cast_one] at e
    exact e
  · intro A R _ _ U
    have gcd (m n : ℕ) (x y : A) (hx : U.albaneseAction x = m)
        (hy : U.albaneseAction y = n) :
        ∃ z, U.albaneseAction z = (Nat.gcd m n : R) := by
      refine ⟨Nat.gcdA m n • x + Nat.gcdB m n • y, ?_⟩
      rw [map_add, map_zsmul, map_zsmul, hx, hy, zsmul_eq_mul, zsmul_eq_mul]
      have h := congrArg (fun t : ℤ => (t : R)) (Nat.gcd_eq_gcd_ab m n)
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h
      rw [h, Nat.cast_comm, Nat.cast_comm n]
    constructor
    · rintro m n ⟨hm, x, hx⟩ ⟨_, y, hy⟩
      obtain ⟨z, hz⟩ := gcd m n x y hx hy
      refine ⟨⟨Nat.gcd_pos_of_pos_left n hm, z, hz⟩, fun h => ⟨z, ?_⟩⟩
      rw [h.gcd_eq_one, Nat.cast_one] at hz
      exact hz
    · intro ns h he
      suffices ∃ z, U.albaneseAction z = (listGcd ns : R) by
        rw [he, Nat.cast_one] at this
        exact this
      clear he
      induction ns with
      | nil => exact ⟨0, by simp [listGcd]⟩
      | cons n ns ih =>
        obtain ⟨_, x, hx⟩ := h n (by simp)
        obtain ⟨y, hy⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
        exact gcd n _ x y hx hy
  · intro A B R S _ _ _ _ U V f φ h
    constructor
    · rintro ⟨z, hz⟩
      unfold IsUniversalZeroCycle at hz
      exact ⟨f z, (h z).trans (by rw [hz, map_one])⟩
    · rintro n ⟨hn, z, hz⟩
      exact ⟨hn, f z, (h z).trans (by rw [hz, map_natCast])⟩
  · intro A R _ _ U deg h d hd hdiv
    constructor
    · rintro ⟨z, hz⟩
      unfold IsUniversalZeroCycle at hz
      have e := hdiv z
      rw [hz, h, ← Nat.cast_one (R := ℤ), Int.natCast_dvd_natCast, Nat.dvd_one] at e
      omega
    · rintro n ⟨_, z, hz⟩
      have e := hdiv z
      rw [hz, ← (show n • (1 : R) = (n : R) from nsmul_one n), map_nsmul, h, nsmul_one, Int.natCast_dvd_natCast] at e
      exact e
  · exact ⟨⟨AddMonoidHom.fst ℤ ℤ, one_ne_zero⟩, ⟨by decide, (2, 0), rfl⟩,
      ⟨by decide, (3, 0), rfl⟩, (1, 0), rfl⟩
  · let U : UniversalCycleSystem ℤ ℤ := ⟨⟨⟨fun z => 2 * z, by simp⟩, mul_add 2⟩, one_ne_zero⟩
    refine ⟨U, ⟨by decide, 1, rfl⟩, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      change 2 * z = 1 at hz
      omega
    · rintro n ⟨_, z, hz⟩
      exact Int.natCast_dvd_natCast.mp ⟨z, hz.symm⟩
