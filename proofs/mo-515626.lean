import OMAStatements.S_mo_515626
import Mathlib

/-!
Generating functions. If a sequence `f` agrees eventually with a polynomial `S` of degree `s`,
then `(1 - X)^(s+1) * mk f` is a polynomial `U` with `U(1) = s! * leadingCoeff S` (the `s`-th
forward difference of `S` is that constant). Writing `SA, SB, SC` for the three series of
partial sums, `(1 - X) * SC = ((1 - X) * SA) * ((1 - X) * SB)`, hence
`(1 - X)^(p+q+3) * W = (1 - X)^(r+3) * U * V` for the three polynomials. Since `U, V, W` do not
vanish at `1`, comparing the order of vanishing at `1` gives `r = p + q` and then `W = U * V`,
which evaluated at `1` is the multiplicativity.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_515626.main := by
  intro a b P Q R hP hQ hR hA hB hC
  have hsub : ∀ (g : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff (k + 1) ((1 - PowerSeries.X) * g)
        = PowerSeries.coeff (k + 1) g - PowerSeries.coeff k g := by
    intro g k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
  have hzero : ∀ (g : PowerSeries ℚ),
      PowerSeries.coeff 0 ((1 - PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
    intro g
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
  have hpart : ∀ c : ℕ → ℚ, (1 - PowerSeries.X) *
      PowerSeries.mk (fun k => ∑ i ∈ Finset.range (k + 1), c i) = PowerSeries.mk c := by
    intro c
    ext k
    cases k with
    | zero =>
      rw [hzero, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp
    | succ k =>
      rw [hsub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        Finset.sum_range_succ _ (k + 1), add_sub_cancel_left]
  have hD : ∀ (F : ℚ → ℚ) (f : ℕ → ℚ) (N : ℕ), (∀ k, N ≤ k → f k = F (k : ℚ)) →
      ∀ (n k : ℕ), N ≤ k →
        PowerSeries.coeff (k + n) ((1 - PowerSeries.X) ^ n * PowerSeries.mk f)
          = (fwdDiff (1 : ℚ))^[n] F (k : ℚ) := by
    intro F f N hf n
    induction n with
    | zero =>
      intro k hk
      rw [pow_zero, one_mul, add_zero, PowerSeries.coeff_mk, Function.iterate_zero, id_eq]
      exact hf k hk
    | succ n ih =>
      intro k hk
      rw [pow_succ', mul_assoc, ← add_assoc, hsub, show k + n + 1 = (k + 1) + n by omega,
        ih (k + 1) (by omega), ih k hk, Function.iterate_succ_apply']
      simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
  have hE : ∀ (g : PowerSeries ℚ) (c : ℚ) (M : ℕ),
      (∀ j, M ≤ j → PowerSeries.coeff j g = c) →
      ∃ U : ℚ[X], (1 - PowerSeries.X) * g = (U : PowerSeries ℚ) ∧ U.eval 1 = c := by
    intro g c M hg
    have hT' : g - PowerSeries.C c * PowerSeries.mk 1
        = ((PowerSeries.trunc M (g - PowerSeries.C c * PowerSeries.mk 1) : ℚ[X]) :
            PowerSeries ℚ) := by
      ext j
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      by_cases hj : j < M
      · rw [if_pos hj]
      · rw [if_neg hj, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
          hg j (by omega), Pi.one_apply, mul_one, sub_self]
    obtain ⟨T, hT⟩ : ∃ T : ℚ[X], g - PowerSeries.C c * PowerSeries.mk 1
        = (T : PowerSeries ℚ) := ⟨_, hT'⟩
    refine ⟨(1 - X) * T + C c, ?_, ?_⟩
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, Polynomial.coe_C, ← hT]
      linear_combination (PowerSeries.C c) *
        (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
    · simp
  have hL : ∀ (f : ℕ → ℚ) (S : ℚ[X]),
      (∀ᶠ k : ℕ in Filter.atTop, S.eval (k : ℚ) = f k) →
      ∃ U : ℚ[X],
        (1 - PowerSeries.X) ^ (S.natDegree + 1) * PowerSeries.mk f = (U : PowerSeries ℚ)
        ∧ U.eval 1 = OMA.S_mo_515626.multiplicity S := by
    intro f S hS
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hS
    have hfac : ∀ x : ℚ, (fwdDiff (1 : ℚ))^[S.natDegree] S.eval x
        = (S.natDegree.factorial : ℚ) * S.leadingCoeff := by
      intro x
      rw [Polynomial.fwdDiff_iter_degree_eq_factorial, mul_comm]
      rfl
    obtain ⟨U, hU, hU1⟩ := hE ((1 - PowerSeries.X) ^ S.natDegree * PowerSeries.mk f)
      ((S.natDegree.factorial : ℚ) * S.leadingCoeff) (N + S.natDegree) (by
        intro j hj
        obtain ⟨k, rfl⟩ : ∃ k, j = k + S.natDegree := ⟨j - S.natDegree, by omega⟩
        rw [hD S.eval f N (fun k hk => (hN k hk).symm) S.natDegree k (by omega), hfac])
    exact ⟨U, by rw [pow_succ', mul_assoc, hU], hU1⟩
  have halg : ∀ (x SA SB SC ma mb U' V' W' : PowerSeries ℚ) (p q r : ℕ),
      x ^ (p + 1) * SA = U' → x ^ (q + 1) * SB = V' → x ^ (r + 1) * SC = W' →
      x * SA = ma → x * SB = mb → x * SC = ma * mb →
      x ^ (p + q + 3) * W' = x ^ (r + 3) * (U' * V') := by
    intro x SA SB SC ma mb U' V' W' p q r hU hV hW hpa hpb hpc
    linear_combination (-(x ^ (p + q + 3))) * hW + x ^ (p + q + r + 3) * hpc
      - x ^ (p + q + r + 3) * mb * hpa - x ^ (p + q + r + 3) * x * SA * hpb
      + x ^ (r + 3) * x ^ (q + 1) * SB * hU + x ^ (r + 3) * U' * hV
  have h1X : (1 - X : ℚ[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  have hroot : ∀ (m d : ℕ) (G H : ℚ[X]), G.eval 1 ≠ 0 →
      (1 - X) ^ m * G = (1 - X) ^ (m + (d + 1)) * H → False := by
    intro m d G H hG h
    rw [pow_add, mul_assoc] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero m h1X) h
    apply hG
    rw [h2]
    simp
  obtain ⟨U, hU, hU1⟩ := hL (fun k => ∑ i ∈ Finset.range (k + 1), (a i : ℚ)) P hA
  obtain ⟨V, hV, hV1⟩ := hL (fun k => ∑ i ∈ Finset.range (k + 1), (b i : ℚ)) Q hB
  obtain ⟨W, hW, hW1⟩ := hL (fun k => ∑ r ∈ Finset.range (k + 1),
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (a ij.1 : ℚ) * (b ij.2 : ℚ)) R hC
  have hpa : (1 - PowerSeries.X) *
      PowerSeries.mk (fun k => ∑ i ∈ Finset.range (k + 1), (a i : ℚ))
      = PowerSeries.mk (fun i => (a i : ℚ)) := hpart _
  have hpb : (1 - PowerSeries.X) *
      PowerSeries.mk (fun k => ∑ i ∈ Finset.range (k + 1), (b i : ℚ))
      = PowerSeries.mk (fun i => (b i : ℚ)) := hpart _
  have hpc : (1 - PowerSeries.X) * PowerSeries.mk (fun k => ∑ r ∈ Finset.range (k + 1),
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, (a ij.1 : ℚ) * (b ij.2 : ℚ))
      = PowerSeries.mk (fun i => (a i : ℚ)) * PowerSeries.mk (fun i => (b i : ℚ)) := by
    rw [hpart]
    ext r
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  have key := halg _ _ _ _ _ _ _ _ _ _ _ _ hU hV hW hpa hpb hpc
  have keyP : (1 - X) ^ (P.natDegree + Q.natDegree + 3) * W
      = (1 - X) ^ (R.natDegree + 3) * (U * V) := by
    refine Polynomial.coe_inj.mp ?_
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
    exact key
  have hW0 : W.eval 1 ≠ 0 := by
    rw [hW1]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Polynomial.leadingCoeff_ne_zero.mpr hR)
  have hUV0 : (U * V).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, hU1, hV1]
    exact mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Polynomial.leadingCoeff_ne_zero.mpr hP))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Polynomial.leadingCoeff_ne_zero.mpr hQ))
  have hdeg : P.natDegree + Q.natDegree = R.natDegree := by
    rcases lt_trichotomy (P.natDegree + Q.natDegree) R.natDegree with h | h | h
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      have e : P.natDegree + Q.natDegree + d + 1 + 3
          = P.natDegree + Q.natDegree + 3 + (d + 1) := by omega
      rw [hd, e] at keyP
      exact hroot _ d W (U * V) hW0 keyP
    · exact h
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      have e : P.natDegree + Q.natDegree + 3 = R.natDegree + 3 + (d + 1) := by omega
      rw [e] at keyP
      exact hroot _ d (U * V) W hUV0 keyP.symm
  refine ⟨hdeg.symm, ?_⟩
  rw [← hdeg] at keyP
  have h3 := mul_left_cancel₀ (pow_ne_zero _ h1X) keyP
  rw [← hW1, ← hU1, ← hV1, h3, Polynomial.eval_mul]
