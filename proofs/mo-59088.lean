import OMAStatements.S_mo_59088
import Mathlib

/-!
The curve equation is preserved by the Frobenius `(x,y) ↦ (x^5,y^5)` since `(x^5-x)^5 =
x^25 - x^5` in characteristic five. The point `(0,0)` lies on the curve, giving a nonzero
value of `F`. The iterate `F^[n]` acts on curve points as `(x,y) ↦ (x^(5^n), y^(5^n))`.
If it fixed every `aj x y`, injectivity would give `x^(5^n) = x` for every `x` (every `x`
has a `y` since `K` is algebraically closed), so `X^(5^n) = X` as polynomials over the
infinite field `K`, which is false by comparing the coefficient of `X`.
-/

open OMA.S_mo_59088 in
theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  have frob : ∀ x y : K, onCurve x y → onCurve (x^5) (y^5) := by
    intro x y h
    unfold onCurve at h ⊢
    calc (y^5)^2 = (y^2)^5 := by ring
      _ = (x^5 - x)^5 := by rw [h]
      _ = (x^5)^5 - x^5 := sub_pow_expChar _ _
  refine ⟨frob, ?_⟩
  intro J _ aj F hne hinj hF
  have h00 : onCurve (0:K) 0 := by
    show (0:K)^2 = 0^5 - 0
    ring
  refine ⟨⟨aj 0 0, ?_⟩, ?_, ?_⟩
  · rw [hF 0 0 h00]
    exact hne _ _ (frob 0 0 h00)
  · intro x y h
    exact ⟨x^5, y^5, frob x y h, hF x y h⟩
  · intro n hn
    have hit : ∀ k : ℕ, ∀ x y : K, onCurve x y →
        onCurve (x^(5^k)) (y^(5^k)) ∧ F^[k] (aj x y) = aj (x^(5^k)) (y^(5^k)) := by
      intro k
      induction k with
      | zero =>
        intro x y h
        rw [pow_zero, pow_one, pow_one]
        exact ⟨h, rfl⟩
      | succ k ih =>
        intro x y h
        obtain ⟨h1, h2⟩ := ih (x^5) (y^5) (frob x y h)
        have e : ∀ z : K, (z^5)^(5^k) = z^(5^(k+1)) := fun z => by rw [← pow_mul, pow_succ']
        simp only [e] at h1 h2
        refine ⟨h1, ?_⟩
        rw [Function.iterate_succ_apply, hF x y h, h2]
    by_contra hall
    have key : ∀ x : K, x^(5^n) = x := by
      intro x
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (x^5 - x)
      have hc : onCurve x z := by
        show z^2 = x^5 - x
        rw [hz]
        ring
      obtain ⟨hc', hit'⟩ := hit n x z hc
      by_contra hx
      apply hall
      refine ⟨x, z, hc, ?_⟩
      rw [hit']
      intro heq
      exact hx (hinj _ _ _ _ hc' hc heq)
    have hpoly : (Polynomial.X ^ (5^n) : Polynomial K) = Polynomial.X :=
      Polynomial.funext (fun r => by rw [Polynomial.eval_pow, Polynomial.eval_X, key])
    have h5 : (1:ℕ) ≠ 5^n := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]
      omega
    have := congrArg (fun p => Polynomial.coeff p 1) hpoly
    simp only [Polynomial.coeff_X_pow, Polynomial.coeff_X_one, if_neg h5] at this
    exact zero_ne_one this
