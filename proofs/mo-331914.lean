import OMAStatements.S_mo_331914
import Mathlib

/-!
The first coordinate of `F` is additive. It kills the finite part `0 × Fin 11` (every element
there has order dividing 11), and is `n ↦ n r` on `ℤ × 0` with `r` the first coordinate of `F t`.
Surjectivity then forces `r = ±1`. Write `u = (0,1)`. In the source `t u = u³ t`; applying `F`
and comparing second coordinates gives `9^r q ≡ 3 q (mod 11)` with `q ≠ 0`, impossible since
`9 ≢ 3` and `9⁴ ≢ 3` modulo 11.
-/

open OMA.S_mo_331914 in
theorem OMA.solution : type_of% @OMA.S_mo_331914.main := by
  rintro ⟨F, hinj, hsurj, hF⟩
  have h1 : ∀ x y, (F (op 3 x y)).1 = (F x).1 + (F y).1 := by
    intro x y
    have := congrArg Prod.fst (hF x y)
    exact this
  have h2 : ∀ x y, (F (op 3 x y)).2.val =
      ((F x).2.val + 9 ^ (((F x).1 % 5).toNat) * (F y).2.val) % 11 := by
    intro x y
    have := congrArg (fun p : Int × Fin 11 => p.2.val) (hF x y)
    exact this
  have k0 : 9 ^ (((0 : Int) % 5).toNat) = 1 := by decide
  have k1 : 9 ^ (((1 : Int) % 5).toNat) = 9 := by decide
  have km : 9 ^ (((-1 : Int) % 5).toNat) = 6561 := by decide
  have d1 : op 3 ((0 : Int), (0 : Fin 11)) ((0 : Int), (0 : Fin 11)) = ((0 : Int), (0 : Fin 11)) := by
    decide
  have he1 : (F ((0 : Int), (0 : Fin 11))).1 = 0 := by
    have := h1 ((0 : Int), (0 : Fin 11)) ((0 : Int), (0 : Fin 11))
    rw [d1] at this
    omega
  have he2 : (F ((0 : Int), (0 : Fin 11))).2.val = 0 := by
    have := h2 ((0 : Int), (0 : Fin 11)) ((0 : Int), (0 : Fin 11))
    rw [d1, he1, k0, one_mul] at this
    have := (F ((0 : Int), (0 : Fin 11))).2.isLt
    omega
  have hFe : F ((0 : Int), (0 : Fin 11)) = ((0 : Int), (0 : Fin 11)) :=
    Prod.ext he1 (Fin.ext he2)
  have hpow : ∀ a : Fin 11,
      (fun z => op 3 z ((0 : Int), a))^[11] ((0 : Int), (0 : Fin 11)) = ((0 : Int), (0 : Fin 11)) := by
    decide
  have hit : ∀ a : Fin 11, ∀ n : Nat,
      (F ((fun z => op 3 z ((0 : Int), a))^[n] ((0 : Int), (0 : Fin 11)))).1
        = n * (F ((0 : Int), a)).1 := by
    intro a n
    induction n with
    | zero =>
      show (F ((0 : Int), (0 : Fin 11))).1 = ((0 : Nat) : Int) * (F ((0 : Int), a)).1
      rw [he1]
      simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [h1, ih]
      push_cast
      ring
  have hpsi : ∀ a : Fin 11, (F ((0 : Int), a)).1 = 0 := by
    intro a
    have := hit a 11
    rw [hpow a, he1] at this
    omega
  have hstep : ∀ n : Int, op 3 (n, (0 : Fin 11)) t = (n + 1, (0 : Fin 11)) := by
    intro n
    refine Prod.ext rfl (Fin.ext ?_)
    show ((0 : Fin 11).val + 3 ^ ((n % 5).toNat) * (0 : Fin 11).val) % 11 = (0 : Fin 11).val
    simp
  have hlin : ∀ n : Int, (F (n, (0 : Fin 11))).1 = n * (F t).1 := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [he1, zero_mul]
    | succ i ih =>
      have := h1 ((i : Int), (0 : Fin 11)) t
      rw [hstep] at this
      rw [this, ih]
      ring
    | pred i ih =>
      have := h1 (-(i : Int) - 1, (0 : Fin 11)) t
      rw [hstep, sub_add_cancel, ih] at this
      linear_combination -this
  obtain ⟨x, hx⟩ := hsurj ((1 : Int), (0 : Fin 11))
  have hdecomp : op 3 ((0 : Int), x.2) (x.1, (0 : Fin 11)) = x := by
    refine Prod.ext (zero_add x.1) (Fin.ext ?_)
    show (x.2.val + 3 ^ (((0 : Int) % 5).toNat) * 0) % 11 = x.2.val
    rw [mul_zero, add_zero]
    exact Nat.mod_eq_of_lt x.2.isLt
  have hFx1 : (F x).1 = 1 := by rw [hx]
  have hx1 := h1 ((0 : Int), x.2) (x.1, (0 : Fin 11))
  rw [hdecomp, hFx1, hpsi, hlin] at hx1
  have hm : x.1 * (F t).1 = 1 := by linarith
  have hr : (F t).1 = 1 ∨ (F t).1 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hq : (F ((0 : Int), (1 : Fin 11))).2.val ≠ 0 := by
    intro hq0
    have hFF : F ((0 : Int), (1 : Fin 11)) = F ((0 : Int), (0 : Fin 11)) := by
      rw [hFe]
      exact Prod.ext (hpsi 1) (Fin.ext hq0)
    exact absurd (hinj _ _ hFF) (by decide)
  have hqlt := (F ((0 : Int), (1 : Fin 11))).2.isLt
  have d2 : op 3 t ((0 : Int), (1 : Fin 11)) = ((1 : Int), (3 : Fin 11)) := by decide
  have d3 : op 3 ((0 : Int), (1 : Fin 11)) ((0 : Int), (1 : Fin 11)) = ((0 : Int), (2 : Fin 11)) := by
    decide
  have d4 : op 3 ((0 : Int), (1 : Fin 11)) ((0 : Int), (2 : Fin 11)) = ((0 : Int), (3 : Fin 11)) := by
    decide
  have d5 : op 3 ((0 : Int), (3 : Fin 11)) t = ((1 : Int), (3 : Fin 11)) := by decide
  have A := h2 t ((0 : Int), (1 : Fin 11))
  have B := h2 ((0 : Int), (3 : Fin 11)) t
  have C := h2 ((0 : Int), (1 : Fin 11)) ((0 : Int), (2 : Fin 11))
  have D := h2 ((0 : Int), (1 : Fin 11)) ((0 : Int), (1 : Fin 11))
  rw [d2] at A
  rw [d5, hpsi, k0, one_mul] at B
  rw [d4, hpsi, k0, one_mul] at C
  rw [d3, hpsi, k0, one_mul] at D
  rcases hr with hr | hr
  · rw [hr, k1] at A
    omega
  · rw [hr, km] at A
    omega
