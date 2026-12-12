import OMAStatements.S_mo_278118
import Mathlib

/-!
1. Invariance: for `i ≥ m`, `(g v) i = ∑ j, g i j v j` and every term vanishes (either `j < i`,
   so `g i j = 0`, or `j ≥ i ≥ m`, so `v j = 0`).
2. If `0 ≠ w ∈ W` has a nonzero coordinate `k ≠ 0`, the unipotent upper triangular matrix
   `g = 1 + (w k)⁻¹ E₀ₖ` satisfies `g w = w + e₀`, so `e₀ = g w - w ∈ W`; otherwise
   `w = (w 0) e₀` and `e₀ = (w 0)⁻¹ w ∈ W`.
3. If both summands were nonzero, `e₀` would lie in `W₁ ⊓ W₂ = ⊥`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_278118.main := by
  intro K _ n m hm hmn
  have hP2 : ∀ W : Submodule K (Fin n → K), W ≤ OMA.S_mo_278118.stdFlag K n m →
      (∀ g, OMA.S_mo_278118.isBorel g → ∀ w ∈ W, g.mulVec w ∈ W) → W ≠ ⊥ →
      Pi.single (⟨0, by omega⟩ : Fin n) (1 : K) ∈ W := by
    intro W _ hinv hne
    obtain ⟨z, hz⟩ : ∃ z : Fin n, z = ⟨0, by omega⟩ := ⟨_, rfl⟩
    have hz0 : z.val = 0 := by rw [hz]
    rw [← hz]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_cases hk : ∃ k : Fin n, k ≠ z ∧ w k ≠ 0
    · obtain ⟨k, hkz, hwk⟩ := hk
      obtain ⟨g, hg_def⟩ : ∃ g : Matrix (Fin n) (Fin n) K,
          g = 1 + Matrix.of (fun a b => if a = z ∧ b = k then (w k)⁻¹ else 0) := ⟨_, rfl⟩
      have hlow : ∀ i j : Fin n, j < i → g i j = 0 := by
        intro i j hji
        have hne' : ¬ (i = z ∧ j = k) := by
          intro h
          have h1 : j.val < i.val := hji
          have h2 : i.val = 0 := by rw [h.1, hz0]
          omega
        rw [hg_def, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hji).symm, Matrix.of_apply,
          if_neg hne', add_zero]
      have hdiag : ∀ i : Fin n, g i i = 1 := by
        intro i
        rw [hg_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
          if_neg (fun h => hkz (h.2.symm.trans h.1)), add_zero]
      have hg : OMA.S_mo_278118.isBorel g := by
        refine ⟨?_, hlow⟩
        rw [Matrix.det_of_isUpperTriangular (fun i j hji => hlow i j hji),
          Finset.prod_eq_one (fun i _ => hdiag i)]
        exact isUnit_one
      have hgw : g.mulVec w = w + Pi.single z 1 := by
        rw [hg_def, Matrix.add_mulVec, Matrix.one_mulVec]
        congr 1
        funext a
        change ∑ b, (if a = z ∧ b = k then (w k)⁻¹ else 0) * w b =
          (Pi.single z (1 : K) : Fin n → K) a
        rw [Finset.sum_eq_single k (fun b _ hb => by rw [if_neg (fun h => hb h.2), zero_mul])
          (fun h => absurd (Finset.mem_univ k) h)]
        by_cases ha : a = z
        · rw [if_pos ⟨ha, rfl⟩, ha, Pi.single_eq_same, inv_mul_cancel₀ hwk]
        · rw [if_neg (fun h => ha h.1), zero_mul, Pi.single_eq_of_ne ha]
      have h1 := hinv g hg w hw
      rw [hgw] at h1
      have h2 := W.sub_mem h1 hw
      rw [add_sub_cancel_left] at h2
      exact h2
    · have hall : ∀ k : Fin n, k ≠ z → w k = 0 := fun k hkz => by
        by_contra h
        exact hk ⟨k, hkz, h⟩
      have hwz : w z ≠ 0 := by
        intro h
        apply hw0
        funext k
        by_cases hkz : k = z
        · rw [hkz, h, Pi.zero_apply]
        · rw [hall k hkz, Pi.zero_apply]
      have hsm : (w z)⁻¹ • w = Pi.single z 1 := by
        funext k
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hkz : k = z
        · rw [hkz, Pi.single_eq_same, inv_mul_cancel₀ hwz]
        · rw [hall k hkz, mul_zero, Pi.single_eq_of_ne hkz]
      rw [← hsm]
      exact W.smul_mem _ hw
  refine ⟨?_, hP2, ?_⟩
  · intro g hg v hv
    have hv' : ∀ i : Fin n, m ≤ i.val → v i = 0 := hv
    show ∀ i : Fin n, m ≤ i.val → g.mulVec v i = 0
    intro i hi
    change ∑ j, g i j * v j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j < i
    · rw [hg.2 i j hji, zero_mul]
    · have h1 : i ≤ j := not_lt.mp hji
      have h2 : i.val ≤ j.val := h1
      rw [hv' j (by omega), mul_zero]
  · intro W₁ W₂ h₁ h₂ hi₁ hi₂ _ hinf
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨n₁, n₂⟩ := hcon
    have hmem : Pi.single (⟨0, by omega⟩ : Fin n) (1 : K) ∈ W₁ ⊓ W₂ :=
      ⟨hP2 W₁ h₁ hi₁ n₁, hP2 W₂ h₂ hi₂ n₂⟩
    rw [hinf] at hmem
    have h0 := congrFun ((Submodule.mem_bot K).1 hmem) (⟨0, by omega⟩ : Fin n)
    rw [Pi.single_eq_same, Pi.zero_apply] at h0
    exact one_ne_zero h0
