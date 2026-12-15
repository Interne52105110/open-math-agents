import OMAStatements.S_mo_291175
import Mathlib

/-!
Identify the Pascal recurrence with Nat.choose. Reduce the matrix equations in ZMod,
using the companion polynomial at one to eliminate the second coordinate.
-/

open OMA.S_mo_291175 in
theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  have ch (n k : ℕ) : natChoose n k = n.choose k := by
    induction n generalizing k with
    | zero => cases k <;> rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => rw [natChoose, ih, ih, Nat.choose_succ_succ]
  have red (p : ℕ) (x : ℤ) : ((x % (p : ℤ) : ℤ) : ZMod p) = (x : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (Int.emod_emod _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have pr := Nat.prime_def.mpr hp
    have c0 : cyclotomicShiftCoeff p 0 = p := (ch p 1).trans (Nat.choose_one_right _)
    refine ⟨?_, ?_, c0, ?_⟩
    · rw [cyclotomicShiftCoeff, ch, Nat.sub_add_cancel pr.one_lt.le, Nat.choose_self]
    · intro j hj
      rw [cyclotomicShiftCoeff, ch]
      have h := pr.dvd_choose_pow (n := 1) (k := j+1) (by omega) (by simpa using hj.ne)
      simpa using h
    · rw [c0]
      exact Nat.not_dvd_of_pos_of_lt pr.pos (show p < p*p by nlinarith [pr.two_le])
  · intro p l hp hl ne
    have hn : ¬ p ∣ l := fun h => (hl.2 p h).elim (by have := hp.1; omega) ne
    have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    have h : (l : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact hn
    obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((l : ZMod p)⁻¹)
    refine ⟨hn, u, (ZMod.intCast_eq_intCast_iff' _ _ _).mp ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hu, mul_inv_cancel₀ h, Int.cast_one]
  · intro p n _ _ h
    generalize p ^ n = m at *
    have hn : (-1 : ℤ) % m ≠ 1 % (m : ℤ) := by
      intro he
      have hd : (m : ℤ) ∣ 1 - (-1) := Int.modEq_iff_dvd.mp he
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1 - (-1)) hd
      omega
    refine ⟨by rw [neg_mul_neg, one_mul], hn, ?_⟩
    rintro ⟨a,b,c,d⟩ det eq
    simp only [mat2Mod, mat2Id, Prod.mk.injEq, ← ZMod.intCast_eq_intCast_iff'] at eq
    apply hn
    rw [← det, mat2Det, ← ZMod.intCast_eq_intCast_iff']
    simp [eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]
  · intro p hp _ u hu
    have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    have hu0 := hu
    rw [Ne, ← ZMod.intCast_eq_intCast_iff', Int.cast_one] at hu
    simp only [mat2Act, mat2Det, ordInertiaMat, mat2Mod, Prod.mk.injEq,
      ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_mul, Int.cast_add, red, Int.cast_zero, Int.cast_one]
    simp
    refine ⟨?_, hu0⟩
    intro x
    rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hu)]
  · intro p hp a b hir
    have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    have hn := hir 1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
    push_cast at hn
    simp only [mat2Act, mat2Det, ssInertiaMat, mat2Mod, Prod.mk.injEq,
      ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_mul, Int.cast_add, red, Int.cast_zero, Int.cast_one, Int.cast_neg]
    simp only [zero_mul, one_mul, mul_one, zero_add, sub_neg_eq_add, true_and]
    intro x y
    constructor
    · rintro ⟨hx, hy⟩
      have hz : (1 * 1 - (a : ZMod p) * 1 + b) * y = 0 := by
        linear_combination -hx - hy
      have yy := (mul_eq_zero.mp hz).resolve_left (by simpa only [one_mul] using hn)
      exact ⟨by rw [← hx, yy, mul_zero], yy⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  · have check (p : ℕ) (b : ℤ)
        (h : ∀ x : ZMod p, ¬ x * x - 0 * x + (b : ZMod p) = 0) :
        ∀ t : ℤ, ¬ (p : ℤ) ∣ t * t - 0 * t + b := by
        intro t
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_sub,
          Int.cast_mul, Int.cast_mul, Int.cast_zero]
        exact h _
    exact ⟨check 3 1 (by decide), check 5 2 (by decide), check 7 1 (by decide)⟩
  · intro p hp a
    have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    have e (x : ℤ) : (frobPoly p a x : ZMod p) = x * ((x : ZMod p) - a) := by
      simp [frobPoly, mul_sub, mul_comm]
    have roots (x : ℤ) : (p : ℤ) ∣ frobPoly p a x ↔ (p : ℤ) ∣ x ∨ (p : ℤ) ∣ x-a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, e, mul_eq_zero, ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [← ZMod.intCast_eq_intCast_iff', e, Int.cast_mul, Int.cast_sub]
    · intro ha
      refine ⟨(roots _).mpr (.inl (dvd_zero _)), (roots _).mpr (.inr (by simp)), ?_,
        fun x => (roots x).mp⟩
      rw [Int.zero_emod]
      exact mt Int.dvd_of_emod_eq_zero ha
    · intro ha x
      rw [roots, or_iff_left_of_imp (fun h => by simpa using dvd_add h ha)]
  · decide +kernel
