import OMAStatements.S_mo_309159
import Mathlib

/-!
Let `C A` be the second compound matrix of `A` (the 2 x 2 minors on rows and columns indexed by
pairs). Cauchy-Binet for 2 x 2 minors gives `C (A * B) = C A * C B`, and `C 1 = 1`.
For symmetric `Y`, `M Y` equals `N Y`, the linear part of `C (1 + Y) = 1 + N Y + C Y`.
With the spectral theorem `Y = U * D * star U`, `U * star U = 1`, this gives
`N Y = C U * N D * C (star U)`, and `N D` is diagonal with entries `d_i + d_p`.
Taking determinants, `det (C U) * det (C (star U)) = det (C 1) = 1`.
-/

open OMA.S_mo_309159 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_309159.main := by
  intro k Y hY
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin k) (Fin k) ℝ → Matrix (Pairs k) (Pairs k) ℝ,
      ∀ A s t, C A s t = A s.1.1 t.1.1 * A s.1.2 t.1.2 - A s.1.1 t.1.2 * A s.1.2 t.1.1 :=
    ⟨fun A s t => A s.1.1 t.1.1 * A s.1.2 t.1.2 - A s.1.1 t.1.2 * A s.1.2 t.1.1,
      fun _ _ _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin k) (Fin k) ℝ → Matrix (Pairs k) (Pairs k) ℝ,
      ∀ A s t, N A s t = (1 : Matrix (Fin k) (Fin k) ℝ) s.1.1 t.1.1 * A s.1.2 t.1.2
        + A s.1.1 t.1.1 * (1 : Matrix (Fin k) (Fin k) ℝ) s.1.2 t.1.2
        - (1 : Matrix (Fin k) (Fin k) ℝ) s.1.1 t.1.2 * A s.1.2 t.1.1
        - A s.1.1 t.1.2 * (1 : Matrix (Fin k) (Fin k) ℝ) s.1.2 t.1.1 :=
    ⟨fun A s t => (1 : Matrix (Fin k) (Fin k) ℝ) s.1.1 t.1.1 * A s.1.2 t.1.2
        + A s.1.1 t.1.1 * (1 : Matrix (Fin k) (Fin k) ℝ) s.1.2 t.1.2
        - (1 : Matrix (Fin k) (Fin k) ℝ) s.1.1 t.1.2 * A s.1.2 t.1.1
        - A s.1.1 t.1.2 * (1 : Matrix (Fin k) (Fin k) ℝ) s.1.2 t.1.1, fun _ _ _ => rfl⟩
  -- sums over pairs as half sums over all ordered pairs
  have half : ∀ h : Fin k → Fin k → ℝ, (∀ a b, h a b = h b a) → (∀ a, h a a = 0) →
      ∑ a, ∑ b, h a b = 2 * ∑ u : Pairs k, h u.1.1 u.1.2 := by
    intro h hsym hdiag
    have e1 : ∑ u : Pairs k, h u.1.1 u.1.2
        = ∑ x : Fin k × Fin k, if x.1 < x.2 then h x.1 x.2 else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun x : Fin k × Fin k => by simp) (fun x => h x.1 x.2)).symm
    have e2 : ∑ x : Fin k × Fin k, (if x.1 < x.2 then h x.1 x.2 else 0)
        = ∑ x : Fin k × Fin k, (if x.2 < x.1 then h x.1 x.2 else 0) :=
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by rw [hsym]; rfl)
    have e3 : ∀ x : Fin k × Fin k, h x.1 x.2
        = (if x.1 < x.2 then h x.1 x.2 else 0) + (if x.2 < x.1 then h x.1 x.2 else 0) := by
      intro x
      rcases lt_trichotomy x.1 x.2 with hx | hx | hx
      · rw [if_pos hx, if_neg (lt_asymm hx), add_zero]
      · simp [hx, hdiag]
      · rw [if_neg (lt_asymm hx), if_pos hx, zero_add]
    calc ∑ a, ∑ b, h a b = ∑ x : Fin k × Fin k, h x.1 x.2 := (Fintype.sum_prod_type' h).symm
      _ = (∑ x : Fin k × Fin k, if x.1 < x.2 then h x.1 x.2 else 0)
          + ∑ x : Fin k × Fin k, if x.2 < x.1 then h x.1 x.2 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => e3 x)
      _ = 2 * ∑ u : Pairs k, h u.1.1 u.1.2 := by rw [← e2, e1]; ring
  -- Cauchy-Binet for 2 x 2 minors
  have hCmul : ∀ A B : Matrix (Fin k) (Fin k) ℝ, C A * C B = C (A * B) := by
    intro A B
    ext s t
    have h2 := half (fun a b => (A s.1.1 a * A s.1.2 b - A s.1.1 b * A s.1.2 a)
        * (B a t.1.1 * B b t.1.2 - B a t.1.2 * B b t.1.1)) (fun a b => by ring)
        (fun a => by ring)
    have h3 : ∑ a, ∑ b, (A s.1.1 a * A s.1.2 b - A s.1.1 b * A s.1.2 a)
        * (B a t.1.1 * B b t.1.2 - B a t.1.2 * B b t.1.1)
        = ∑ a, ∑ b, ((A s.1.1 a * B a t.1.1) * (A s.1.2 b * B b t.1.2)
            - (A s.1.1 a * B a t.1.2) * (A s.1.2 b * B b t.1.1))
          + ∑ a, ∑ b, ((A s.1.1 b * B b t.1.1) * (A s.1.2 a * B a t.1.2)
            - (A s.1.1 b * B b t.1.2) * (A s.1.2 a * B a t.1.1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    have h4 : ∑ a, ∑ b, ((A s.1.1 b * B b t.1.1) * (A s.1.2 a * B a t.1.2)
            - (A s.1.1 b * B b t.1.2) * (A s.1.2 a * B a t.1.1))
        = ∑ a, ∑ b, ((A s.1.1 a * B a t.1.1) * (A s.1.2 b * B b t.1.2)
            - (A s.1.1 a * B a t.1.2) * (A s.1.2 b * B b t.1.1)) := Finset.sum_comm
    have h5 : ∑ a, ∑ b, ((A s.1.1 a * B a t.1.1) * (A s.1.2 b * B b t.1.2)
            - (A s.1.1 a * B a t.1.2) * (A s.1.2 b * B b t.1.1))
        = (∑ a, A s.1.1 a * B a t.1.1) * (∑ b, A s.1.2 b * B b t.1.2)
          - (∑ a, A s.1.1 a * B a t.1.2) * (∑ b, A s.1.2 b * B b t.1.1) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_mul_sum]
    rw [Matrix.mul_apply, hC, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [hC] at h2 ⊢
    linarith
  have hC1 : C 1 = 1 := by
    ext ⟨⟨i, p⟩, hip⟩ ⟨⟨j, q⟩, hjq⟩
    rw [hC]
    simp only [Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq, ite_and]
    dsimp only at hip hjq
    split_ifs <;> subst_vars <;> first | omega | ring1
  have hexp : ∀ Z, C (1 + Z) = 1 + N Z + C Z := by
    intro Z
    rw [← hC1]
    ext s t
    simp only [hC, hN, Matrix.add_apply]
    ring
  have hconj : ∀ U V Z : Matrix (Fin k) (Fin k) ℝ, U * V = 1 →
      N (U * Z * V) = C U * N Z * C V := by
    intro U V Z hUV
    have e1 : C (1 + U * Z * V) = C U * C (1 + Z) * C V := by
      rw [hCmul, hCmul, mul_add, add_mul, mul_one, hUV]
    have e2 : C (U * Z * V) = C U * C Z * C V := by rw [hCmul, hCmul]
    have e3 : C U * C V = 1 := by rw [hCmul, hUV, hC1]
    rw [hexp, hexp, e2] at e1
    simp only [mul_add, add_mul, mul_one, e3] at e1
    rwa [add_left_inj, add_right_inj] at e1
  have hND : ∀ d : Fin k → ℝ, N (diagonal d) = diagonal (fun s : Pairs k => d s.1.1 + d s.1.2) := by
    intro d
    ext ⟨⟨i, p⟩, hip⟩ ⟨⟨j, q⟩, hjq⟩
    rw [hN]
    simp only [Matrix.one_apply, Matrix.diagonal_apply, Subtype.mk.injEq, Prod.mk.injEq, ite_and]
    dsimp only at hip hjq
    split_ifs <;> subst_vars <;> first | omega | ring1
  have hMN : ∀ Z : Matrix (Fin k) (Fin k) ℝ, (∀ a b, Z a b = Z b a) → M Z = N Z := by
    intro Z hs
    ext ⟨⟨i, p⟩, hip⟩ ⟨⟨j, q⟩, hjq⟩
    rw [hN]
    simp only [M, entry, Matrix.one_apply]
    dsimp only at hip hjq
    rw [hs q i, hs j i]
    split_ifs <;> subst_vars <;> first | omega | ring1
  have hs : ∀ a b, Y a b = Y b a := by
    intro a b
    have := hY.apply a b
    rw [star_trivial] at this
    exact this.symm
  have hUV : (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      * star (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have hspec := hY.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  have hdet : (C (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)).det
      * (C (star (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ))).det = 1 := by
    rw [← det_mul, hCmul, hUV, hC1, det_one]
  rw [hMN Y hs]
  conv_lhs => rw [hspec]
  rw [hconj _ _ _ hUV, det_mul, det_mul, hND, det_diagonal]
  linear_combination (∏ s : Pairs k, (hY.eigenvalues s.1.1 + hY.eigenvalues s.1.2)) * hdet
