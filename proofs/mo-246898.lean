import OMAStatements.S_mo_246898
import Mathlib

/-!
Counterexample: e = E12, h = diag(1,-1), f = E21 and e' = -e, h' = h, f' = -f. Both are
sl2-triples, the only Levi subalgebra containing e (or -e) is sl itself (a centralizer of an
invertible traceless t containing E12 forces t to be nilpotent), and par h = par h' trivially.
But e and -e are not conjugate under SL2(R): g e = -e g forces g10 = 0, g00 = -g11, so
det g = -g11^2 cannot be 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246898.main) := by
  intro hmain
  have hn : IsNilpotent (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hn' : IsNilpotent (!![0, -1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have ht : OMA.S_mo_246898.triple !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 0; 1, 0] := by
    unfold OMA.S_mo_246898.triple
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
  have ht' : OMA.S_mo_246898.triple !![0, -1; 0, 0] !![1, 0; 0, -1] !![0, 0; -1, 0] := by
    unfold OMA.S_mo_246898.triple
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_246898.br, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin : ∀ s : ℝ, s ≠ 0 →
      OMA.S_mo_246898.minimal (!![0, s; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) OMA.S_mo_246898.sl := by
    intro s hs
    unfold OMA.S_mo_246898.minimal OMA.S_mo_246898.levi
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · norm_num [OMA.S_mo_246898.sl, Matrix.trace_fin_two_of]
    · intro K hK he _
      rcases hK with rfl | ⟨t, htr, hdet, rfl⟩
      · exact fun _ hx => hx
      · exfalso
        obtain ⟨_, hc⟩ := he
        have h00 : s * t 1 0 = 0 := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hc 0) 0
        have h01 : s * t 1 1 = t 0 0 * s := by
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hc 0) 1
        have htr' : t 0 0 + t 1 1 = 0 := by
          rw [← Matrix.trace_fin_two]
          exact htr
        have h10 : t 1 0 = 0 := (mul_eq_zero.mp h00).resolve_left hs
        have h3 : s * t 1 1 = 0 := by linear_combination (1 / 2 : ℝ) * h01 + (s / 2) * htr'
        have h11 : t 1 1 = 0 := (mul_eq_zero.mp h3).resolve_left hs
        exact hdet (by rw [Matrix.det_fin_two, h10, h11]; ring)
  obtain ⟨g, hdet, hg⟩ := hmain !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 0; 1, 0]
    !![0, -1; 0, 0] !![1, 0; 0, -1] !![0, 0; -1, 0] hn hn' ht ht'
    ⟨OMA.S_mo_246898.sl, hmin 1 one_ne_zero, hmin (-1) (by norm_num)⟩ rfl
  have a : g 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hg 0) 0
  have b : g 0 0 = -g 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hg 0) 1
  rw [Matrix.det_fin_two, a, b] at hdet
  nlinarith [sq_nonneg (g 1 1)]
