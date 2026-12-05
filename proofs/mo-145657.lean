import OMAStatements.S_mo_145657
import Mathlib

/-!
Key step: if y . F x is nonzero then x . F y = 0. Otherwise take a unit m orthogonal to F x and
F y; then x, y, m are independent (dot with F x and F y), while F x, F y, F m all lie in the
plane orthogonal to m, so they are dependent.
Now take a, b = F a (so b . F a = 1 and hence a . F b = 0) and c the normalised F a + F b.
Then c . F a and c . F b are nonzero, so a . F c = b . F c = 0; also c . F c = 0. As a, b, c are
independent, F c = 0, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145657.main := by
  rintro ⟨F, hF, hS⟩
  have hF' : ∀ X, X.1 ⬝ᵥ (F X).1 = 0 := fun X => by rw [dotProduct_comm]; exact hF X
  have H : ∀ (u : Fin 3 → Fin 3 → ℝ), LinearIndependent ℝ u → ∀ v : Fin 3 → ℝ,
      (∀ i, u i ⬝ᵥ v = 0) → v = 0 := by
    intro u hu v hv
    have hA : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
    apply Matrix.mulVec_injective_iff_isUnit.mpr hA
    rw [Matrix.mulVec_zero]
    funext i
    exact hv i
  have K : ∀ a b : Fin 3 → ℝ, ∃ m, m ≠ 0 ∧ a ⬝ᵥ m = 0 ∧ b ⬝ᵥ m = 0 := by
    intro a b
    have hdet : (Matrix.of ![a, b, b]).det = 0 :=
      Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
    obtain ⟨m, hm0, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact ⟨m, hm0, congrFun hm 0, congrFun hm 1⟩
  have N : ∀ m : Fin 3 → ℝ, m ≠ 0 → ∃ M : OMA.S_mo_145657.S2, ∃ r : ℝ, M.1 = r • m := by
    intro m hm0
    have hnn : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have hpos : 0 < m ⬝ᵥ m :=
      lt_of_le_of_ne hnn (fun h => hm0 (dotProduct_self_eq_zero.mp h.symm))
    have hss := Real.mul_self_sqrt hnn
    have hs : Real.sqrt (m ⬝ᵥ m) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hinv := inv_mul_cancel₀ hs
    refine ⟨⟨(Real.sqrt (m ⬝ᵥ m))⁻¹ • m, ?_⟩, (Real.sqrt (m ⬝ᵥ m))⁻¹, rfl⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (-((Real.sqrt (m ⬝ᵥ m))⁻¹ * (Real.sqrt (m ⬝ᵥ m))⁻¹)) * hss
      + ((Real.sqrt (m ⬝ᵥ m))⁻¹ * Real.sqrt (m ⬝ᵥ m) + 1) * hinv
  have G : ∀ (u0 u1 u2 w g : Fin 3 → ℝ), ∑ i, g i • ![u0, u1, u2] i = 0 →
      g 0 * (u0 ⬝ᵥ w) + g 1 * (u1 ⬝ᵥ w) + g 2 * (u2 ⬝ᵥ w) = 0 := by
    intro u0 u1 u2 w g hg
    have h1 : (∑ i, g i • ![u0, u1, u2] i) ⬝ᵥ w = 0 ⬝ᵥ w := by rw [hg]
    rw [Fin.sum_univ_three, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, zero_dotProduct] at h1
    exact h1
  have L : ∀ x y : OMA.S_mo_145657.S2, y.1 ⬝ᵥ (F x).1 ≠ 0 → x.1 ⬝ᵥ (F y).1 = 0 := by
    intro x y hyx
    by_contra hxy
    obtain ⟨m, hm0, hm1, hm2⟩ := K (F x).1 (F y).1
    obtain ⟨M, r, hM⟩ := N m hm0
    have hMx : M.1 ⬝ᵥ (F x).1 = 0 := by
      rw [hM, smul_dotProduct, dotProduct_comm, hm1, smul_zero]
    have hMy : M.1 ⬝ᵥ (F y).1 = 0 := by
      rw [hM, smul_dotProduct, dotProduct_comm, hm2, smul_zero]
    have hind : LinearIndependent ℝ ![x.1, y.1, M.1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have E1 := G x.1 y.1 M.1 (F x).1 g hg
      have E2 := G x.1 y.1 M.1 (F y).1 g hg
      have E3 := G x.1 y.1 M.1 M.1 g hg
      rw [hF' x, hMx] at E1
      have g1 : g 1 = 0 := by
        have h : g 1 * (y.1 ⬝ᵥ (F x).1) = 0 := by linarith
        exact (mul_eq_zero.mp h).resolve_right hyx
      rw [hF' y, hMy] at E2
      have g0 : g 0 = 0 := by
        have h : g 0 * (x.1 ⬝ᵥ (F y).1) = 0 := by linarith
        exact (mul_eq_zero.mp h).resolve_right hxy
      rw [g0, g1, M.2] at E3
      have g2 : g 2 = 0 := by linarith
      intro i
      fin_cases i
      exacts [g0, g1, g2]
    have hFxM : (F x).1 ⬝ᵥ M.1 = 0 := by rw [dotProduct_comm]; exact hMx
    have hFyM : (F y).1 ⬝ᵥ M.1 = 0 := by rw [dotProduct_comm]; exact hMy
    have hz := H _ (hS x y M hind) M.1 (by
      intro i
      fin_cases i
      exacts [hFxM, hFyM, hF M])
    have h1 := M.2
    rw [hz, dotProduct_zero] at h1
    exact zero_ne_one h1
  have he : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  obtain ⟨a, -, -⟩ := N _ he
  have hb : (F a).1 ⬝ᵥ (F a).1 ≠ 0 := by rw [(F a).2]; exact one_ne_zero
  have hab : a.1 ⬝ᵥ (F (F a)).1 = 0 := L a (F a) hb
  have hFbFa : (F (F a)).1 ⬝ᵥ (F a).1 = 0 := hF (F a)
  have hsum : (F a).1 + (F (F a)).1 ≠ 0 := by
    intro h
    have h1 : ((F a).1 + (F (F a)).1) ⬝ᵥ (F a).1 = 0 ⬝ᵥ (F a).1 := by rw [h]
    rw [add_dotProduct, (F a).2, hFbFa, add_zero, zero_dotProduct] at h1
    exact one_ne_zero h1
  obtain ⟨c, r, hc⟩ := N _ hsum
  have hcFa : c.1 ⬝ᵥ (F a).1 = r := by
    rw [hc, smul_dotProduct, add_dotProduct, (F a).2, hFbFa, add_zero, smul_eq_mul, mul_one]
  have hcFb : c.1 ⬝ᵥ (F (F a)).1 = r := by
    rw [hc, smul_dotProduct, add_dotProduct, dotProduct_comm (F a).1, hFbFa, (F (F a)).2,
      zero_add, smul_eq_mul, mul_one]
  have hr : r ≠ 0 := by
    intro hr0
    have h1 := c.2
    rw [hc, hr0, zero_smul, dotProduct_zero] at h1
    exact zero_ne_one h1
  have hac : a.1 ⬝ᵥ (F c).1 = 0 := L a c (by rw [hcFa]; exact hr)
  have hbc : (F a).1 ⬝ᵥ (F c).1 = 0 := L (F a) c (by rw [hcFb]; exact hr)
  have hind : LinearIndependent ℝ ![a.1, (F a).1, c.1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have E1 := G a.1 (F a).1 c.1 (F (F a)).1 g hg
    have E2 := G a.1 (F a).1 c.1 a.1 g hg
    have E3 := G a.1 (F a).1 c.1 (F a).1 g hg
    rw [hab, dotProduct_comm (F a).1, hFbFa, hcFb] at E1
    have g2 : g 2 = 0 := by
      have h : g 2 * r = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right hr
    rw [a.2, hF a, g2] at E2
    have g0 : g 0 = 0 := by linarith
    rw [hF' a, (F a).2, hcFa, g0, g2] at E3
    have g1 : g 1 = 0 := by linarith
    intro i
    fin_cases i
    exacts [g0, g1, g2]
  have hz := H _ hind (F c).1 (by
    intro i
    fin_cases i
    exacts [hac, hbc, hF' c])
  have h1 := (F c).2
  rw [hz, dotProduct_zero] at h1
  exact zero_ne_one h1
