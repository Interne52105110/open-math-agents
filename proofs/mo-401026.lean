import OMAStatements.S_mo_401026
import Mathlib

/-!
Lift representatives componentwise. Cancellation after mapping to a group
makes the quotient universal, while zero in the integers identifies opposite units.
-/

open OMA.S_mo_401026 in
theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ i hi x
    induction x using Quotient.ind with
    | _ p =>
      obtain ⟨a, ha⟩ := hi p.1
      obtain ⟨b, hb⟩ := hi p.2
      refine ⟨Quotient.mk (grothSetoid M) (a,b), ?_⟩
      change Quotient.mk (grothSetoid N) (i a, i b) = _
      rw [ha, hb]
  · intro M _ x y
    constructor
    · change Quotient.mk (grothSetoid M) (x,1) = Quotient.mk _ (y,1) ↔ _
      constructor
      · intro e
        obtain ⟨z, hz⟩ := Quotient.exact e
        exact ⟨z, by simpa using hz⟩
      · rintro ⟨z, hz⟩
        exact Quotient.sound ⟨z, by simpa using hz⟩
    · intro h
      rw [mul_pow, inv_pow, ← map_pow, ← map_pow, h, mul_inv_cancel]
  · refine ⟨ℤ, inferInstance, 1, -1, by decide, by decide, ?_⟩
    apply mul_inv_eq_one.mpr
    change Quotient.mk (grothSetoid ℤ) (1,1) = Quotient.mk _ (-1,1)
    exact Quotient.sound ⟨0, by simp⟩
  · intro M G _ _ P
    let g : M × M → G := fun p => P p.1 / P p.2
    have hg : ∀ p q, (grothSetoid M).r p q → g p = g q := by
      rintro p q ⟨c, hc⟩
      apply div_eq_div_iff_mul_eq_mul.mpr
      have e := congrArg P hc
      simp only [map_mul] at e
      exact mul_right_cancel e
    let Q : Groth M →* G :=
      { toFun := Quotient.lift g hg
        map_one' := by change P 1 / P 1 = 1; exact div_self' _
        map_mul' := by
          intro a b
          induction a using Quotient.ind with
          | _ p =>
            induction b using Quotient.ind with
            | _ q =>
              change P (p.1 * q.1) / P (p.2 * q.2) = g p * g q
              simp only [g, map_mul, div_eq_mul_inv, mul_inv_rev]
              ac_rfl }
    have hQ : Q.comp (of M) = P := by
      ext x
      change P x / P 1 = P x
      rw [map_one, div_one]
    refine ⟨Q, hQ, ?_⟩
    intro R hR
    apply MonoidHom.ext
    intro a
    induction a using Quotient.ind with
    | _ p =>
      have e : Quotient.mk (grothSetoid M) p = of M p.1 * (of M p.2)⁻¹ := by
        change Quotient.mk _ p = Quotient.mk (grothSetoid M) (p.1 * 1, 1 * p.2)
        rw [mul_one, one_mul]
      rw [e, map_mul, map_inv, map_mul, map_inv]
      have he (z : M) : R (of M z) = Q (of M z) :=
        DFunLike.congr_fun (hR.trans hQ.symm) z
      rw [he, he]
