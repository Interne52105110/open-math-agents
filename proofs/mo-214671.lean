import OMAStatements.S_mo_214671
import Mathlib

/-!
Take a product of linear factors with distinct integer roots at least two.
Its logarithm on the unit torus is continuous and nonnegative. Multiplication
by a large monomial dilutes the normalized integral while preserving the
distinct vertical components of the real zero set off the axes.
-/

open OMA.S_mo_214671 MvPolynomial MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214671.main) := by
  classical
  rintro ⟨ε, N, he, h⟩
  let a (i : Fin (N+1)) : ℤ := i.val + 2
  let P : MvPolynomial (Fin 2) ℤ := ∏ i : Fin (N+1), (C (a i) - X 0)
  let v (t : unitInterval × unitInterval) := circlePoint t.1
  let g (t : unitInterval × unitInterval) := ∏ i : Fin (N+1), ‖(a i : ℂ) - v t‖
  have hv (t) : ‖v t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hg (t) : 1 ≤ g t := by
    apply Finset.one_le_prod
    intro i _
    have hb : (2 : ℝ) ≤ ‖(a i : ℂ)‖ := by
      rw [Complex.norm_intCast]
      apply le_trans _ (le_abs_self _)
      unfold a
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    linarith [norm_sub_norm_le (a i : ℂ) (v t), hv t]
  have hc : Continuous (fun t => Real.log (g t)) := by
    apply Continuous.log _ (fun t => (lt_of_lt_of_le zero_lt_one (hg t)).ne')
    unfold g v circlePoint
    fun_prop
  have hvP (t : unitInterval × unitInterval) :
      ‖P.eval₂ (Int.castRingHom ℂ) ![circlePoint t.1, circlePoint t.2]‖ = g t := by
    change ‖eval₂Hom (Int.castRingHom ℂ) ![circlePoint t.1, circlePoint t.2] P‖ = _
    simp only [P, map_prod, map_sub, eval₂Hom_C, eval₂Hom_X']
    simp [norm_prod, g, v]
  have hp : P ≠ 0 := by
    intro hz
    have hh := hvP (0,0)
    rw [hz, eval₂_zero, norm_zero] at hh
    exact (not_lt_of_ge (hg (0,0))) (by rw [← hh]; norm_num)
  let L := ∫ t, Real.log (g t)
  obtain ⟨m, hm⟩ := exists_nat_gt (L / ε)
  let F : MvPolynomial (Fin 2) ℤ := X 0 ^ (m+1) * P
  have hd : F.totalDegree = m + 1 + P.totalDegree := by
    unfold F
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) hp, totalDegree_X_pow]
  have hd' : 0 < F.totalDegree := by omega
  have hl : logValue F = fun t => Real.log (g t) := by
    funext t
    unfold logValue F
    rw [eval₂_mul, norm_mul, hvP, eval₂_pow, eval₂_X, norm_pow]
    change Real.log (‖v t‖ ^ (m+1) * g t) = _
    rw [hv, one_pow, one_mul]
  have hL : 0 ≤ L := integral_nonneg fun t => Real.log_nonneg (hg t)
  have heq : normalizedMahler F = L / F.totalDegree := by
    unfold normalizedMahler
    rw [hl]
  have hlt : normalizedMahler F < ε := by
    rw [heq, div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ he]
    exact hm.trans_le (by exact_mod_cast (show m ≤ F.totalDegree by omega))
  let p (i : Fin (N+1)) : ℝ × ℝ := (a i, 1)
  have hz (x : ℝ × ℝ) : x ∈ torusZeros F ↔
      x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ∃ i, (a i : ℝ) = x.1 := by
    change (x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ eval₂Hom (Int.castRingHom ℝ) ![x.1,x.2] F = 0) ↔ _
    by_cases hx : x.1 = 0
    · simp [hx]
    simp only [F, P, map_mul, map_pow, map_prod, map_sub, eval₂Hom_C, eval₂Hom_X']
    simp [hx, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hpoints (i) : p i ∈ torusZeros F := by
    rw [hz]
    refine ⟨?_, one_ne_zero, i, rfl⟩
    change (a i : ℝ) ≠ 0
    unfold a
    push_cast
    positivity
  have hi : Integrable (logValue F) := by
    rw [hl]
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply h F hd' hi (by rw [heq]; exact div_nonneg hL (by positivity)) hlt p hpoints
  intro i j hij
  let S := connectedComponentIn (torusZeros F) (p i)
  have hf : (Prod.fst '' S).Finite := by
    apply (Set.finite_range (fun k => (a k : ℝ))).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ((hz x).mp (connectedComponentIn_subset _ _ hx)).2.2
  have hs : IsPreconnected (Prod.fst '' S) :=
    isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
  have hj : p j ∈ S := by
    change connectedComponentIn _ (p i) = connectedComponentIn _ (p j) at hij
    unfold S
    rw [hij]
    exact mem_connectedComponentIn (hpoints j)
  have heij : (a i : ℝ) = a j := hs.isDiscrete_iff_subsingleton.mp hf.isDiscrete
    ⟨p i, mem_connectedComponentIn (hpoints i), rfl⟩ ⟨p j, hj, rfl⟩
  apply Fin.ext
  simpa [a] using heij
