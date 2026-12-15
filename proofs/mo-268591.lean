import OMAStatements.S_mo_268591
import Mathlib

/-!
Lift the modular matrix products to integer products. For the valuation
restriction, one of the cubic and quadratic terms has exact valuation v.
Its prime multiplicity is divisible by the corresponding exponent.
-/

open OMA.S_mo_268591 in
theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  have prime (p) (hp : IsPrimeNat p) : Prime (p : ℤ) :=
    Nat.prime_iff_prime_int.mp (Nat.prime_def_lt'.mpr
      ⟨hp.1, fun d hd hlt h => by rcases hp.2 d h with h | h <;> omega⟩)
  have mm (p) (a b c d e f g h : ℤ) :
      mat2Mul p (mat2Mod p (a,b,c,d)) (mat2Mod p (e,f,g,h)) =
      mat2Mod p (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h) := by
    have r (x : ℤ) : x % (p : ℤ) ≡ x [ZMOD (p : ℤ)] := Int.emod_emod _ _
    exact Prod.ext (((r a).mul (r e)).add ((r b).mul (r g)))
      (Prod.ext (((r a).mul (r f)).add ((r b).mul (r h)))
      (Prod.ext (((r c).mul (r e)).add ((r d).mul (r g)))
        (((r c).mul (r f)).add ((r d).mul (r h)))))
  have det (p) (a b c d : ℤ) :
      mat2Det p (mat2Mod p (a,b,c,d)) = (a*d-b*c) % (p : ℤ) := by
    have r (x : ℤ) : x % (p : ℤ) ≡ x [ZMOD (p : ℤ)] := Int.emod_emod _ _
    exact ((r a).mul (r d)).sub ((r b).mul (r c))
  have unip (p : ℕ) (n : ℤ) (hp : IsPrimeNat p) :
      mat2Det p (unipMat p n) = 1 ∧
      (∀ k : ℕ, mat2Pow p (unipMat p n) k = unipMat p ((k : ℤ) * n)) ∧
      ((p : ℤ) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
      (¬ ((p : ℤ) ∣ n) → HasExactOrder p (unipMat p n) p) := by
    have h := hp.1
    have eq (k : ℕ) : mat2Pow p (unipMat p n) k = unipMat p ((k : ℤ) * n) := by
      induction k with
      | zero => simp [mat2Pow, unipMat, mat2Id]
      | succ k ih =>
        rw [mat2Pow, ih]
        unfold unipMat
        rw [mm]
        simp [add_mul, add_comm]
    have iffId (k : ℕ) : mat2Pow p (unipMat p n) k = mat2Id p ↔ (p : ℤ) ∣ k * n := by
      rw [eq]
      simp [unipMat, mat2Id, mat2Mod]
    refine ⟨?_, eq, ?_, ?_⟩
    · rw [unipMat, det, one_mul, mul_zero, sub_zero]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    · intro hd
      exact ⟨by decide, (iffId _).mpr (dvd_mul_of_dvd_right hd _), fun k hk hl => by omega⟩
    · intro hd
      refine ⟨by omega, (iffId _).mpr (dvd_mul_right _ _), ?_⟩
      intro k hk hl he
      have hpk := ((prime p hp).dvd_or_dvd ((iffId k).mp he)).resolve_right hd
      exact hl.not_ge (Nat.le_of_dvd hk (by exact_mod_cast hpk))
  refine ⟨unip, ?_, ?_, ?_, ?_⟩
  · intro v e
    unfold minGoodRedIndex
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left 12 v) (Nat.gcd_pos_of_pos_left v (by decide)),
      ← Nat.gcd_mul_right]
    constructor
    · intro h
      exact Nat.dvd_gcd (dvd_mul_right _ _) (by rwa [mul_comm])
    · intro h
      rw [mul_comm]
      exact h.trans (Nat.gcd_dvd_right _ _)
  · rintro l v A B hp hl ⟨_,hd,hn⟩ ha
    have pr := prime l hp
    have val : 2 ∣ v ∨ 3 ∣ v := by
      rw [show weierstrassD A B = 4*A^3 + 27*B^2 by unfold weierstrassD; ring] at hd hn
      rw [show A*A*A = A^3 by ring] at ha
      by_cases h : (l : ℤ)^(v+1) ∣ A^3
      · have hb := (dvd_add_right (dvd_mul_of_dvd_right ha 4)).mp hd
        have nb : ¬ (l : ℤ)^(v+1) ∣ 27*B^2 := fun q =>
          hn (dvd_add (dvd_mul_of_dvd_right h _) q)
        have eq := emultiplicity_eq_of_dvd_of_not_dvd hb nb
        have n3 : ¬ (l : ℤ) ∣ 3 := fun h =>
          (by omega : ¬ l ≤ 3) (Nat.le_of_dvd (by decide) (by exact_mod_cast h))
        have n27 : ¬ (l : ℤ) ∣ 27 := by
          rw [show (27 : ℤ) = 3^3 by norm_num]
          exact fun h => n3 (pr.dvd_of_dvd_pow h)
        rw [emultiplicity_mul pr, emultiplicity_eq_zero.mpr n27, zero_add,
          emultiplicity_pow pr] at eq
        left
        exact ⟨(emultiplicity (l : ℤ) B).toNat, by
          simpa using congrArg ENat.toNat eq.symm⟩
      · have eq := emultiplicity_eq_of_dvd_of_not_dvd ha h
        rw [emultiplicity_pow pr] at eq
        right
        exact ⟨(emultiplicity (l : ℤ) A).toNat, by
          simpa using congrArg ENat.toNat eq.symm⟩
    refine ⟨val, ?_⟩
    have d := Nat.gcd_dvd_left 12 v
    have g : 2 ∣ Nat.gcd 12 v ∨ 3 ∣ Nat.gcd 12 v :=
      val.imp (Nat.dvd_gcd (by decide)) (Nat.dvd_gcd (by decide))
    unfold minGoodRedIndex
    generalize Nat.gcd 12 v = k at *
    have le := Nat.le_of_dvd (by decide : 0 < 12) d
    interval_cases k <;> revert d g <;> decide
  · intro p _ hp
    have h1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
    have hm : (-1 : ℤ) % (p : ℤ) = (p : ℤ) - 1 := by
      calc
        _ = (-1 + (p : ℤ)*1) % (p : ℤ) := (Int.add_mul_emod_self_left _ _ _).symm
        _ = _ := by rw [mul_one, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    unfold HasExactOrder tameMat2 tameMat3 tameMat4 tameMat6 mat2Id
    simp only [det, mat2Pow, mat2Id, mm, Int.reduceMul, Int.reduceAdd, Int.reduceSub]
    refine ⟨⟨by norm_num [h1], by decide, trivial, ?_⟩,
      ⟨by norm_num [h1], by decide, trivial, ?_⟩,
      ⟨by norm_num [h1], by decide, trivial, ?_⟩,
      ⟨by norm_num [h1], by decide, trivial, ?_⟩⟩
    all_goals
      intro k hk he
      interval_cases k <;>
        simp only [mat2Pow, mat2Id, mm, Int.reduceMul, Int.reduceAdd] <;>
        simp [mat2Mod, h1, hm] <;> omega
  · have u3 := (unip 3 3 ⟨by decide, fun d hd =>
        (Nat.prime_three.eq_one_or_self_of_dvd d hd)⟩).2.2.1 (by decide)
    have u7 := (unip 7 3 ⟨by decide, fun d hd =>
        (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd d hd⟩).2.2.2 (by decide)
    refine ⟨?_, by decide, u3, u7, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
    all_goals unfold IsValAt; decide
