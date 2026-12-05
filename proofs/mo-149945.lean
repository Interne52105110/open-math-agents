import OMAStatements.S_mo_149945
import Mathlib

/-!
The iterates satisfy `f^{n+1} = C π * f^n + (f^n)^q`. Induction gives monicity, the degree
`q^n` and the reduction `X^(q^n)`; all iterates have zero constant term. The factor
`g = C π + (f^n)^(q-1)` is monic of degree `q^n (q-1)`, reduces to a power of `X`, and has
constant term `π`, so it is Eisenstein at the maximal ideal, hence irreducible.
The statement has instance binders that overlap, and the overlapping-instances linter reports
them on every declaration whose expected type shows them. The proof term is therefore given
through a type ascription to `id` of the same proposition; the theorem itself is unchanged.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_149945.main := (by
  intro R _ _ _ _ π hπ hπ2 q f
  have hq1 : 1 < q := Finite.one_lt_card
  have hres : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).mpr hπ
  have hitS : ∀ n, OMA.S_mo_149945.iterate f (n + 1) =
      C π * OMA.S_mo_149945.iterate f n + OMA.S_mo_149945.iterate f n ^ q := by
    intro n
    show f.comp _ = _
    simp only [f, add_comp, mul_comp, C_comp, X_comp, X_pow_comp]
  have hmain : ∀ n : ℕ, (OMA.S_mo_149945.iterate f n).Monic ∧
      (OMA.S_mo_149945.iterate f n).natDegree = q ^ n ∧
      (OMA.S_mo_149945.iterate f n).map (IsLocalRing.residue R) = X ^ (q ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨monic_X, ?_, ?_⟩
      · show (X : R[X]).natDegree = q ^ 0
        rw [pow_zero]
        exact natDegree_X
      · show (X : R[X]).map _ = _
        rw [pow_zero, pow_one, Polynomial.map_X]
    | succ n ih =>
      obtain ⟨hm, hd, hmap⟩ := ih
      rw [hitS n]
      have hdp : (OMA.S_mo_149945.iterate f n ^ q).natDegree = q ^ (n + 1) := by
        rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
      have hpos : 0 < q ^ n := pow_pos (by omega) n
      have hlt : (C π * OMA.S_mo_149945.iterate f n).natDegree <
          (OMA.S_mo_149945.iterate f n ^ q).natDegree := by
        rw [hdp]
        calc (C π * OMA.S_mo_149945.iterate f n).natDegree ≤ q ^ n :=
              (natDegree_C_mul_le _ _).trans hd.le
          _ < q ^ (n + 1) := by rw [pow_succ]; nlinarith
      refine ⟨(hm.pow q).add_of_right (degree_lt_degree hlt), ?_, ?_⟩
      · rw [natDegree_add_eq_right_of_natDegree_lt hlt, hdp]
      · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hres, C_0, zero_mul,
          zero_add, Polynomial.map_pow, hmap, ← pow_mul, pow_succ]
  have hc0 : ∀ n : ℕ, (OMA.S_mo_149945.iterate f n).coeff 0 = 0 := by
    intro n
    induction n with
    | zero =>
      show (X : R[X]).coeff 0 = 0
      exact coeff_X_zero
    | succ n ih =>
      rw [hitS n, coeff_add, coeff_C_mul, ih, mul_zero, zero_add, coeff_zero_eq_eval_zero,
        eval_pow, ← coeff_zero_eq_eval_zero, ih, zero_pow (by omega)]
  refine ⟨?_, ?_, hmain, ?_⟩
  · show X ^ 2 ∣ C π * X + X ^ q - C π * X
    rw [add_sub_cancel_left]
    exact pow_dvd_pow X hq1
  · show (C π * X + X ^ q).map (IsLocalRing.residue R) = X ^ q
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hres, C_0, zero_mul, zero_add,
      Polynomial.map_pow, Polynomial.map_X]
  · intro n
    obtain ⟨hm, hd, hmap⟩ := hmain n
    have hq0 : q - 1 ≠ 0 := by omega
    have hN : (OMA.S_mo_149945.iterate f n ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
      rw [hm.natDegree_pow, hd, mul_comm]
    have hNpos : 0 < q ^ n * (q - 1) := Nat.mul_pos (pow_pos (by omega) n) (by omega)
    have hdeg : (C π).degree < (OMA.S_mo_149945.iterate f n ^ (q - 1)).degree :=
      lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (by rw [hN]; exact hNpos))
    have hgm : (C π + OMA.S_mo_149945.iterate f n ^ (q - 1)).Monic :=
      (hm.pow _).add_of_right hdeg
    have hgd : (C π + OMA.S_mo_149945.iterate f n ^ (q - 1)).natDegree = q ^ n * (q - 1) := by
      rw [natDegree_C_add, hN]
    have hgmap : (C π + OMA.S_mo_149945.iterate f n ^ (q - 1)).map (IsLocalRing.residue R) =
        X ^ (q ^ n * (q - 1)) := by
      rw [Polynomial.map_add, Polynomial.map_C, hres, C_0, zero_add, Polynomial.map_pow, hmap,
        ← pow_mul]
    have hE : (C π + OMA.S_mo_149945.iterate f n ^ (q - 1)).IsEisensteinAt
        (IsLocalRing.maximalIdeal R) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hgm.leadingCoeff]
        exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      · intro k hk
        rw [hgd] at hk
        rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, hgmap, coeff_X_pow, if_neg (by omega)]
      · rw [coeff_add, coeff_C_zero, coeff_zero_eq_eval_zero, eval_pow,
          ← coeff_zero_eq_eval_zero, hc0 n, zero_pow hq0, add_zero]
        exact hπ2
    refine ⟨C π + OMA.S_mo_149945.iterate f n ^ (q - 1), ?_, hgm, hgd, hE,
      hE.irreducible (IsLocalRing.maximalIdeal.isMaximal R).isPrime hgm.isPrimitive
        (by rw [hgd]; exact hNpos)⟩
    have hpq : OMA.S_mo_149945.iterate f n ^ q =
        OMA.S_mo_149945.iterate f n ^ (q - 1) * OMA.S_mo_149945.iterate f n := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hitS n, hpq]
    ring
  : id (type_of% @OMA.S_mo_149945.main))
