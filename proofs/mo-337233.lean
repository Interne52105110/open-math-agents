import OMAStatements.S_mo_337233
import Mathlib

/-!
Take `n = 2`. Inside `sp(4)` we use the principal `sl(2)` (the irreducible 4-dimensional
representation `Sym^3`) written in a symplectic basis of eigenvectors of `Z = diag(1,1,-1,-1)`
chosen so that `Z` maps the weight spaces of weights `3, 1, -1, -3` to those of `-1, -3, 3, 1`.
Then `tr(Z X) = 0` for all `X` in this `sl(2)`. The subalgebra is the span of explicit integer
matrices `E, F, H` with `[E,F] = 2H`, `[H,E] = 2E`, `[H,F] = -2F` (checked over `ℤ` by `decide`
and transported to `ℂ`). Irreducibility: for a nonzero invariant vector `v`, one of `E^3 F^k v`
is a nonzero multiple of a highest weight vector `u`, and `u, F u, F^2 u, F^3 u` span everything.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  have hdec : ∀ x : Fin 2 ⊕ Fin 2 → ℂ,
      x = ((x (Sum.inl 0) + x (Sum.inr 1)) / 2) • (Sum.elim ![1, 0] ![0, 1] : Fin 2 ⊕ Fin 2 → ℂ)
        + ((x (Sum.inl 1) + x (Sum.inr 0)) / 4) • (Sum.elim ![0, 2] ![2, 0] : Fin 2 ⊕ Fin 2 → ℂ)
        + ((x (Sum.inl 0) - x (Sum.inr 1)) / 8) • (Sum.elim ![4, 0] ![0, -4] : Fin 2 ⊕ Fin 2 → ℂ)
        + ((x (Sum.inr 0) - x (Sum.inl 1)) / 16) •
          (Sum.elim ![0, -8] ![8, 0] : Fin 2 ⊕ Fin 2 → ℂ) := by
    intro x
    funext i
    rcases i with i | i <;> fin_cases i <;> simp <;> ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ →+*
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Φ = (Int.castRingHom ℂ).mapMatrix := ⟨_, rfl⟩
  have hΦ' : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) i j, Φ M i j = (M i j : ℂ) := by
    intro M i j
    rw [hΦ]
    rfl
  have hT : ∀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ, Matrix.transpose (Φ M) = Φ (Matrix.transpose M) := by
    intro M
    rw [hΦ]
    rfl
  obtain ⟨Ez, hEz⟩ : ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      M = Matrix.fromBlocks !![0, 0; 2, 0] !![3, 0; 0, -2] !![2, 0; 0, 3] !![0, -2; 0, 0] :=
    ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      M = Matrix.fromBlocks !![0, 1; 0, 0] !![1, 0; 0, 2] !![2, 0; 0, -1] !![0, 0; -1, 0] :=
    ⟨_, rfl⟩
  obtain ⟨Hz, hHz⟩ : ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      M = Matrix.fromBlocks !![1, 0; 0, -1] !![0, 2; 2, 0] !![0, 2; 2, 0] !![-1, 0; 0, 1] :=
    ⟨_, rfl⟩
  obtain ⟨Zz, hZz⟩ : ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      M = Matrix.fromBlocks 1 0 0 (-1) := ⟨_, rfl⟩
  have z1 : Ez * Fz - Fz * Ez = Hz + Hz := by rw [hEz, hFz, hHz]; decide +kernel
  have z2 : Hz * Ez - Ez * Hz = Ez + Ez := by rw [hEz, hHz]; decide +kernel
  have z3 : Hz * Fz - Fz * Hz = -(Fz + Fz) := by rw [hFz, hHz]; decide +kernel
  have z4 : Matrix.transpose Ez * Matrix.J (Fin 2) ℤ + Matrix.J (Fin 2) ℤ * Ez = 0 := by
    rw [hEz]; decide +kernel
  have z5 : Matrix.transpose Fz * Matrix.J (Fin 2) ℤ + Matrix.J (Fin 2) ℤ * Fz = 0 := by
    rw [hFz]; decide +kernel
  have z6 : Matrix.transpose Hz * Matrix.J (Fin 2) ℤ + Matrix.J (Fin 2) ℤ * Hz = 0 := by
    rw [hHz]; decide +kernel
  have z7 : Matrix.trace (Zz * Ez) = 0 := by rw [hZz, hEz]; decide +kernel
  have z8 : Matrix.trace (Zz * Fz) = 0 := by rw [hZz, hFz]; decide +kernel
  have z9 : Matrix.trace (Zz * Hz) = 0 := by rw [hZz, hHz]; decide +kernel
  have w0 : Ez * (Ez * Ez) =
      Matrix.fromBlocks !![0, -18; 0, 0] !![18, 0; 0, 0] !![0, 0; 0, -18] !![0, 0; 18, 0] := by
    rw [hEz]; decide +kernel
  have w1 : Ez * (Ez * (Ez * Fz)) =
      Matrix.fromBlocks !![36, 0; 0, 0] !![0, -36; 0, 0] !![0, 0; 36, 0] !![0, 0; 0, -36] := by
    rw [hEz, hFz]; decide +kernel
  have w2 : Ez * (Ez * (Ez * (Fz * Fz))) =
      Matrix.fromBlocks !![0, 72; 0, 0] !![72, 0; 0, 0] !![0, 0; 0, 72] !![0, 0; 72, 0] := by
    rw [hEz, hFz]; decide +kernel
  have w3 : Ez * (Ez * (Ez * (Fz * (Fz * Fz)))) =
      Matrix.fromBlocks !![144, 0; 0, 0] !![0, 144; 0, 0] !![0, 0; 144, 0] !![0, 0; 0, 144] := by
    rw [hEz, hFz]; decide +kernel
  have hJ : Matrix.J (Fin 2) ℂ = Φ (Matrix.J (Fin 2) ℤ) := by
    ext i j
    rw [hΦ']
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
  have hZ : OMA.S_mo_337233.centerGen 2 = Φ Zz := by
    ext i j
    rw [hΦ', hZz]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [OMA.S_mo_337233.centerGen, Matrix.one_apply]
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, E = Φ Ez := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, F = Φ Fz := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, H = Φ Hz := ⟨_, rfl⟩
  let _ : LieRing (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := OMA.S_mo_337233.instMatLieRing 2
  have hbr : ∀ x y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, ⁅x, y⁆ = x * y - y * x :=
    fun _ _ => rfl
  have hEF : ⁅E, F⁆ = (2 : ℂ) • H := by
    rw [hbr, hE, hF, hH, ← map_mul, ← map_mul, ← map_sub, z1, map_add]
    module
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := by
    rw [hbr, hE, hH, ← map_mul, ← map_mul, ← map_sub, z2, map_add]
    module
  have hHF : ⁅H, F⁆ = (-2 : ℂ) • F := by
    rw [hbr, hF, hH, ← map_mul, ← map_mul, ← map_sub, z3, map_neg, map_add]
    module
  have hFE : ⁅F, E⁆ = (-2 : ℂ) • H := by rw [← lie_skew, hEF, neg_smul]
  have hEH : ⁅E, H⁆ = (-2 : ℂ) • E := by rw [← lie_skew, hHE, neg_smul]
  have hFH : ⁅F, H⁆ = (2 : ℂ) • F := by rw [← lie_skew, hHF, neg_smul, neg_neg]
  let L : LieSubalgebra ℂ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
    { carrier := {X | ∃ a b c : ℂ, X = a • E + b • F + c • H}
      add_mem' := by
        rintro x y ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
        exact ⟨a + a', b + b', c + c', by module⟩
      zero_mem' := ⟨0, 0, 0, by simp⟩
      smul_mem' := by
        rintro r x ⟨a, b, c, rfl⟩
        exact ⟨r * a, r * b, r * c, by module⟩
      lie_mem' := by
        rintro x y ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
        refine ⟨2 * (c * a' - a * c'), 2 * (b * c' - c * b'), 2 * (a * b' - b * a'), ?_⟩
        simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, hEF, hHE, hHF, hFE, hEH, hFH,
          smul_zero]
        module }
  have hEL : E ∈ L := ⟨1, 0, 0, by simp⟩
  have hFL : F ∈ L := ⟨0, 1, 0, by simp⟩
  have hsp : ∀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      Matrix.transpose M * Matrix.J (Fin 2) ℤ + Matrix.J (Fin 2) ℤ * M = 0 →
      Φ M ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
    intro M hM
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
      Matrix.mul_neg, eq_neg_iff_add_eq_zero, hJ, hT, ← map_mul, ← map_mul, ← map_add, hM,
      map_zero]
  have htr : ∀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ, Matrix.trace (Zz * M) = 0 →
      Matrix.trace (OMA.S_mo_337233.centerGen 2 * Φ M) = 0 := by
    intro M hM
    rw [hZ, ← map_mul, hΦ, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, hM, map_zero]
  refine ⟨2, L, by norm_num, ?_, ?_, ?_⟩
  · rintro X ⟨a, b, c, rfl⟩
    rw [hE, hF, hH]
    exact add_mem (add_mem (SMulMemClass.smul_mem a (hsp Ez z4))
      (SMulMemClass.smul_mem b (hsp Fz z5))) (SMulMemClass.smul_mem c (hsp Hz z6))
  · rintro X ⟨a, b, c, rfl⟩
    rw [hE, hF, hH]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, htr Ez z7,
      htr Fz z8, htr Hz z9, smul_zero, add_zero]
  · intro W hW
    have hEW : ∀ v ∈ W, E.mulVec v ∈ W := hW E hEL
    have hFW : ∀ v ∈ W, F.mulVec v ∈ W := hW F hFL
    by_cases h0 : W = ⊥
    · exact Or.inl h0
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp h0
    obtain ⟨u, hu⟩ : ∃ u : Fin 2 ⊕ Fin 2 → ℂ, u = Sum.elim ![1, 0] ![0, 1] := ⟨_, rfl⟩
    have hsc : ∀ c : ℂ, c ≠ 0 → c • u ∈ W → u ∈ W := by
      intro c hc h
      have := W.smul_mem c⁻¹ h
      rwa [inv_smul_smul₀ hc] at this
    have k0 : E.mulVec (E.mulVec (E.mulVec v)) =
        (18 * (v (Sum.inr 0) - v (Sum.inl 1))) • u := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, hE, ← map_mul, ← map_mul, w0]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        simp [hΦ', hu, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
    have k1 : E.mulVec (E.mulVec (E.mulVec (F.mulVec v))) =
        (36 * (v (Sum.inl 0) - v (Sum.inr 1))) • u := by
      simp only [Matrix.mulVec_mulVec]
      rw [hE, hF, ← map_mul, ← map_mul, ← map_mul, w1]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        simp [hΦ', hu, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
    have k2 : E.mulVec (E.mulVec (E.mulVec (F.mulVec (F.mulVec v)))) =
        (72 * (v (Sum.inl 1) + v (Sum.inr 0))) • u := by
      simp only [Matrix.mulVec_mulVec]
      rw [hE, hF, ← map_mul, ← map_mul, ← map_mul, ← map_mul, w2]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        simp [hΦ', hu, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
    have k3 : E.mulVec (E.mulVec (E.mulVec (F.mulVec (F.mulVec (F.mulVec v))))) =
        (144 * (v (Sum.inl 0) + v (Sum.inr 1))) • u := by
      simp only [Matrix.mulVec_mulVec]
      rw [hE, hF, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, w3]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        simp [hΦ', hu, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
    have huW : u ∈ W := by
      by_cases c1 : v (Sum.inr 0) - v (Sum.inl 1) = 0
      · by_cases c2 : v (Sum.inl 0) - v (Sum.inr 1) = 0
        · by_cases c3 : v (Sum.inl 1) + v (Sum.inr 0) = 0
          · by_cases c4 : v (Sum.inl 0) + v (Sum.inr 1) = 0
            · exfalso
              apply hv0
              have hA : ∀ i : Fin 2, v (Sum.inl i) = 0 := by
                rw [Fin.forall_fin_two]
                exact ⟨by linear_combination (c2 + c4) / 2, by linear_combination (c3 - c1) / 2⟩
              have hB : ∀ i : Fin 2, v (Sum.inr i) = 0 := by
                rw [Fin.forall_fin_two]
                exact ⟨by linear_combination (c1 + c3) / 2, by linear_combination (c4 - c2) / 2⟩
              funext i
              rcases i with i | i
              · exact hA i
              · exact hB i
            · have h := hEW _ (hEW _ (hEW _ (hFW _ (hFW _ (hFW _ hv)))))
              rw [k3] at h
              exact hsc _ (mul_ne_zero (by norm_num) c4) h
          · have h := hEW _ (hEW _ (hEW _ (hFW _ (hFW _ hv))))
            rw [k2] at h
            exact hsc _ (mul_ne_zero (by norm_num) c3) h
        · have h := hEW _ (hEW _ (hEW _ (hFW _ hv)))
          rw [k1] at h
          exact hsc _ (mul_ne_zero (by norm_num) c2) h
      · have h := hEW _ (hEW _ (hEW _ hv))
        rw [k0] at h
        exact hsc _ (mul_ne_zero (by norm_num) c1) h
    have hu1 := hFW _ huW
    have hu2 := hFW _ hu1
    have hu3 := hFW _ hu2
    rw [Submodule.eq_top_iff']
    intro x
    have hFu1 : F.mulVec u = Sum.elim ![0, 2] ![2, 0] := by
      rw [hF, hFz, hu]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        norm_num [hΦ', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hFu2 : F.mulVec (Sum.elim ![0, 2] ![2, 0]) = Sum.elim ![4, 0] ![0, -4] := by
      rw [hF, hFz]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        norm_num [hΦ', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hFu3 : F.mulVec (Sum.elim ![4, 0] ![0, -4]) = Sum.elim ![0, -8] ![8, 0] := by
      rw [hF, hFz]
      funext i
      rcases i with i | i <;> fin_cases i <;>
        norm_num [hΦ', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    rw [hFu1] at hu1
    rw [hFu1, hFu2] at hu2
    rw [hFu1, hFu2, hFu3] at hu3
    rw [hdec x, ← hu]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hu1))
      (W.smul_mem _ hu2)) (W.smul_mem _ hu3)
