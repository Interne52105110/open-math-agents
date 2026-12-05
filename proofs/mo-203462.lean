import OMAStatements.S_mo_203462
import Mathlib

/-!
For two non-proportional nonzero vectors `v, w` of `K^3`, some coordinate of the cross product
`v × w` is nonzero, so the linear form `x ↦ (v × x)_k` vanishes at `v` but not at `w`.
For each `i`, the product of such forms over `j ≠ i` (vanishing at `p j`, not at `p i`),
times a power of a coordinate that is nonzero at `p i`, is a form `G i` of degree `d`
(as `m - 1 ≤ d`) vanishing exactly at the other points. Then
`F = ∑ i, (y i / G i (p i)) * G i` interpolates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hm p hp hpp y
  classical
  obtain ⟨L, hLdef⟩ : ∃ L : (Fin 3 → K) → Fin 3 → MvPolynomial (Fin 3) K, ∀ v k,
      L v k = MvPolynomial.C (v (k + 1)) * MvPolynomial.X (k + 2)
        - MvPolynomial.C (v (k + 2)) * MvPolynomial.X (k + 1) := ⟨_, fun _ _ => rfl⟩
  have hLh : ∀ v k, (L v k).IsHomogeneous 1 := by
    intro v k
    rw [hLdef]
    exact (MvPolynomial.isHomogeneous_C_mul_X (R := K) _ _).sub
      (MvPolynomial.isHomogeneous_C_mul_X (R := K) _ _)
  have hLe : ∀ v k x, MvPolynomial.eval x (L v k)
      = v (k + 1) * x (k + 2) - v (k + 2) * x (k + 1) := by
    intro v k x
    rw [hLdef]
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have key : ∀ v w : Fin 3 → K, v ≠ 0 → (∀ c : K, w ≠ c • v) →
      ∃ k : Fin 3, v (k + 1) * w (k + 2) - v (k + 2) * w (k + 1) ≠ 0 := by
    intro v w hv hw
    by_contra hcon
    rw [not_exists] at hcon
    have h0 : v 1 * w 2 - v 2 * w 1 = 0 := not_not.1 (hcon 0)
    have h1 : v 2 * w 0 - v 0 * w 2 = 0 := not_not.1 (hcon 1)
    have h2 : v 0 * w 1 - v 1 * w 0 = 0 := not_not.1 (hcon 2)
    have sol : ∀ c : K, w 0 = c * v 0 → w 1 = c * v 1 → w 2 = c * v 2 → False := by
      intro c e0 e1 e2
      apply hw c
      funext l
      fin_cases l
      exacts [e0, e1, e2]
    by_cases a0 : v 0 = 0
    · by_cases a1 : v 1 = 0
      · have a2 : v 2 ≠ 0 := by
          intro a2
          apply hv
          funext l
          fin_cases l
          exacts [a0, a1, a2]
        apply sol (w 2 / v 2)
        · rw [div_mul_eq_mul_div, eq_div_iff a2]
          linear_combination h1
        · rw [div_mul_eq_mul_div, eq_div_iff a2]
          linear_combination -h0
        · exact (div_mul_cancel₀ (w 2) a2).symm
      · apply sol (w 1 / v 1)
        · rw [div_mul_eq_mul_div, eq_div_iff a1]
          linear_combination -h2
        · exact (div_mul_cancel₀ (w 1) a1).symm
        · rw [div_mul_eq_mul_div, eq_div_iff a1]
          linear_combination h0
    · apply sol (w 0 / v 0)
      · exact (div_mul_cancel₀ (w 0) a0).symm
      · rw [div_mul_eq_mul_div, eq_div_iff a0]
        linear_combination h2
      · rw [div_mul_eq_mul_div, eq_div_iff a0]
        linear_combination -h1
  have hk : ∀ i j : Fin m, ∃ k : Fin 3, i ≠ j → MvPolynomial.eval (p i) (L (p j) k) ≠ 0 := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨k, hk⟩ := key (p j) (p i) (hp j) (hpp i j hij)
      exact ⟨k, fun _ => by rw [hLe]; exact hk⟩
  choose κ hκ using hk
  have ha : ∀ i, ∃ a : Fin 3, p i a ≠ 0 := fun i => Function.ne_iff.1 (hp i)
  choose α hα using ha
  obtain ⟨G, hGdef⟩ : ∃ G : Fin m → MvPolynomial (Fin 3) K, ∀ i,
      G i = (∏ j ∈ Finset.univ.erase i, L (p j) (κ i j)) * MvPolynomial.X (α i) ^ (d + 1 - m) :=
    ⟨_, fun _ => rfl⟩
  have hGh : ∀ i, (G i).IsHomogeneous d := by
    intro i
    have hi := i.isLt
    have h1 := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
      (fun j => L (p j) (κ i j)) (fun _ => 1) (fun j _ => hLh _ _)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin] at h1
    have h2 := h1.mul (MvPolynomial.isHomogeneous_X_pow (R := K) (α i) (d + 1 - m))
    have e : m - 1 + (d + 1 - m) = d := by omega
    rw [e] at h2
    rw [hGdef]
    exact h2
  have hGne : ∀ i, MvPolynomial.eval (p i) (G i) ≠ 0 := by
    intro i
    rw [hGdef, map_mul, map_prod, map_pow, MvPolynomial.eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => hκ i j (Finset.ne_of_mem_erase hj).symm)
      (pow_ne_zero _ (hα i))
  have hGz : ∀ i l, l ≠ i → MvPolynomial.eval (p l) (G i) = 0 := by
    intro i l hli
    have hz : MvPolynomial.eval (p l) (L (p l) (κ i l)) = 0 := by
      rw [hLe]
      ring
    rw [hGdef, map_mul, map_prod,
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩) hz, zero_mul]
  refine ⟨∑ i, MvPolynomial.C (y i / MvPolynomial.eval (p i) (G i)) * G i,
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (hGh i).C_mul _), ?_⟩
  intro l
  rw [map_sum, Finset.sum_eq_single l]
  · rw [map_mul, MvPolynomial.eval_C]
    exact div_mul_cancel₀ (y l) (hGne l)
  · intro i _ hil
    rw [map_mul, hGz i l (Ne.symm hil), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h
