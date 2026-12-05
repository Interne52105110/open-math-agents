import OMAStatements.S_mo_194847
import Mathlib

/-!
Rephase only v j: multiply it by w = z / ⟪v i, v j⟫, which has norm c / c = 1. Unit scalars do not
change norms, the moduli of inner products, or the frame sums, so the ETF property is kept, and
⟪v i, w • v j⟫ = w * ⟪v i, v j⟫ = z.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  classical
  intro 𝕜 E ι _ _ _ _ c A v hv hc i j hij z hz
  obtain ⟨h1, h2, h3⟩ := hv
  have hne : inner 𝕜 (v i) (v j) ≠ 0 := by
    intro h0
    have := h2 i j hij
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨w, hwdef⟩ : ∃ w : 𝕜, w = z / inner 𝕜 (v i) (v j) := ⟨_, rfl⟩
  have hw : ‖w‖ = 1 := by
    rw [hwdef, norm_div, hz, h2 i j hij]
    exact div_self hc.ne'
  obtain ⟨u, hu1, hu2, huj⟩ : ∃ u : ι → 𝕜, (∀ k, ‖u k‖ = 1) ∧ (∀ k, k ≠ j → u k = 1) ∧ u j = w :=
    ⟨fun k => if k = j then w else 1, fun k => by dsimp only; split_ifs;exacts [hw, norm_one],
      fun k hk => if_neg hk, if_pos rfl⟩
  refine ⟨u, hu1, hu2, ⟨fun k => ?_, fun k l hkl => ?_, fun x => ?_⟩, ?_⟩
  · rw [norm_smul, hu1, h1, one_mul]
  · rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hu1, hu1,
      one_mul, one_mul, h2 k l hkl]
  · simp only [inner_smul_left, norm_mul, RCLike.norm_conj, hu1, one_mul]
    exact h3 x
  · rw [hu2 i hij, huj, one_smul, inner_smul_right, hwdef, div_mul_cancel₀ _ hne]
