import OMAStatements.S_mo_114015
import Mathlib

/-!
We prove a more general statement by induction on `m`: if `F y` depends only on the coordinates
`y i` with `m ≤ i`, then `coxeterOp m F x` is `(-1)^m` times the sum over `k ≤ m` of
`F (x with coordinate m replaced by x k)` times the Lagrange weight of `k`.
The inductive step uses `coxeterOp (m+1) F = coxeterOp m (divDiff m F)` and the fact that the
Lagrange basis polynomials of the nodes `x 0, ..., x m` sum to `1`, evaluated at `x (m+1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := by
  have key : ∀ (m : ℕ) (F : (ℕ → ℚ) → ℚ) (x : ℕ → ℚ),
      (∀ y y' : ℕ → ℚ, (∀ i, m ≤ i → y i = y' i) → F y = F y') →
      Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
      OMA.S_mo_114015.coxeterOp m F x =
        (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
          F (Function.update x m (x k)) *
            ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹ := by
    intro m
    induction m with
    | zero =>
      intro F x _ _
      simp [OMA.S_mo_114015.coxeterOp]
    | succ m ih =>
      intro F x hF hx
      have hstep : OMA.S_mo_114015.coxeterOp (m + 1) F =
          OMA.S_mo_114015.coxeterOp m (OMA.S_mo_114015.divDiff m F) := by
        simp [OMA.S_mo_114015.coxeterOp, List.range_succ]
      have hG : ∀ y y' : ℕ → ℚ, (∀ i, m ≤ i → y i = y' i) →
          OMA.S_mo_114015.divDiff m F y = OMA.S_mo_114015.divDiff m F y' := by
        intro y y' h
        have h1 : F y = F y' := hF y y' (fun i hi => h i (by omega))
        have h2 : F (y ∘ Equiv.swap m (m + 1)) = F (y' ∘ Equiv.swap m (m + 1)) := by
          apply hF
          intro i hi
          simp only [Function.comp_apply]
          apply h
          by_cases hc : i = m + 1
          · rw [hc, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) hc]
            omega
        simp only [OMA.S_mo_114015.divDiff]
        rw [h1, h2, h m le_rfl, h (m + 1) (Nat.le_succ m)]
      have hx' : Set.InjOn x (Finset.range (m + 1) : Set ℕ) := by
        intro a ha b hb hab
        apply hx _ _ hab
        · simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢
          omega
        · simp only [Finset.coe_range, Set.mem_Iio] at hb ⊢
          omega
      have hGk : ∀ k ∈ Finset.range (m + 1),
          OMA.S_mo_114015.divDiff m F (Function.update x m (x k)) =
            (F x - F (Function.update x (m + 1) (x k))) / (x k - x (m + 1)) := by
        intro k _
        have h1 : F (Function.update x m (x k)) = F x := by
          apply hF
          intro i hi
          rw [Function.update_of_ne (by omega)]
        have h2 : F (Function.update x m (x k) ∘ Equiv.swap m (m + 1)) =
            F (Function.update x (m + 1) (x k)) := by
          apply hF
          intro i hi
          simp only [Function.comp_apply]
          by_cases hc : i = m + 1
          · rw [hc, Equiv.swap_apply_right, Function.update_self, Function.update_self]
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) hc, Function.update_of_ne (by omega),
              Function.update_of_ne hc]
        simp only [OMA.S_mo_114015.divDiff]
        rw [h1, h2, Function.update_self, Function.update_of_ne (by omega)]
      have hne : ∀ k ∈ Finset.range (m + 1), x (m + 1) ≠ x k := by
        intro k hk hxk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        have := hx (by simp) (by simp only [Finset.coe_range, Set.mem_Iio]; omega) hxk
        omega
      have hL : (∏ j ∈ Finset.range (m + 1), (x (m + 1) - x j)) *
          ∑ k ∈ Finset.range (m + 1),
            (∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹) * (x (m + 1) - x k)⁻¹ = 1 := by
        have h0 := congrArg (Polynomial.eval (x (m + 1)))
          (Lagrange.sum_basis hx' (Finset.nonempty_range_add_one (n := m)))
        rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h0
        rw [Finset.mul_sum, ← h0]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Lagrange.eval_basis_not_at_node hk (hne k hk), Lagrange.eval_nodal,
          Lagrange.nodalWeight]
      have hS := eq_inv_of_mul_eq_one_right hL
      have hP : ∀ k ∈ Finset.range (m + 1),
          ∏ j ∈ (Finset.range (m + 1 + 1)).erase k, (x k - x j)⁻¹ =
            (∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹) * (x k - x (m + 1))⁻¹ := by
        intro k hk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        rw [Finset.range_add_one (n := m + 1), Finset.erase_insert_of_ne (by omega),
          Finset.prod_insert (by simp), mul_comm]
      have hQ : ∏ j ∈ (Finset.range (m + 1 + 1)).erase (m + 1), (x (m + 1) - x j)⁻¹ =
          (∏ j ∈ Finset.range (m + 1), (x (m + 1) - x j))⁻¹ := by
        rw [Finset.range_add_one (n := m + 1), Finset.erase_insert (by simp),
          Finset.prod_inv_distrib]
      have hR : ∑ k ∈ Finset.range (m + 1 + 1), F (Function.update x (m + 1) (x k)) *
            ∏ j ∈ (Finset.range (m + 1 + 1)).erase k, (x k - x j)⁻¹ =
          ∑ k ∈ Finset.range (m + 1), F (Function.update x (m + 1) (x k)) *
            ((∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹) * (x k - x (m + 1))⁻¹) +
          F x * (∏ j ∈ Finset.range (m + 1), (x (m + 1) - x j))⁻¹ := by
        rw [Finset.sum_range_succ, Function.update_eq_self, hQ]
        congr 1
        exact Finset.sum_congr rfl (fun k hk => by rw [hP k hk])
      have hE : ∑ k ∈ Finset.range (m + 1),
            OMA.S_mo_114015.divDiff m F (Function.update x m (x k)) *
              ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹ =
          ∑ k ∈ Finset.range (m + 1),
            (F x - F (Function.update x (m + 1) (x k))) / (x k - x (m + 1)) *
              ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)⁻¹ :=
        Finset.sum_congr rfl (fun k hk => by rw [hGk k hk])
      rw [hstep, ih _ x hG hx', hR, hE, ← hS, pow_succ, mul_assoc]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hinv : (x (m + 1) - x k)⁻¹ = -(x k - x (m + 1))⁻¹ := by
        rw [← neg_sub (x k) (x (m + 1)), inv_neg]
      rw [hinv, div_eq_mul_inv]
      ring
  intro m f x hx
  rw [key m (fun y => f (y m)) x (fun y y' h => by rw [h m le_rfl]) hx]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Function.update_self, Finset.prod_inv_distrib, div_eq_mul_inv]
