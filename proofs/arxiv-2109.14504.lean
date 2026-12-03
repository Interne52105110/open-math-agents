import OMAStatements.S_arxiv_2109_14504
import Mathlib

/-!
Lower bound: for any recovery map φ and x in K with N x = 0, both x and -x lie in K with the
same information, so 2 q(x) = q((x - φ 0) - (-x - φ 0)) ≤ CX (q(x - φ 0) + q(-x - φ 0)).
Upper bound: pick φ (N x) = some x' in K with N x' = N x; then x - x' = CK z with z in K and
N z = 0, so q(x - x') = CK q(z) ≤ CK times the section radius.
-/

open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  intro m n K N q CK CX hCK hCX hsym hadd _ hhom htri
  have hneg : ∀ x, q (-x) = q x := by
    intro x
    rw [← neg_one_smul ℝ x, hhom, nnnorm_neg, nnnorm_one, one_mul]
  have hCX0 : (CX : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hCX.ne'
  constructor
  · unfold OMA.S_arxiv_2109_14504.recoveryError
    refine le_iInf fun φ => ?_
    rw [ENNReal.inv_mul_le_iff hCX0 ENNReal.coe_ne_top]
    generalize hS : (⨆ (x' : OMA.S_arxiv_2109_14504.V m) (_ : x' ∈ K),
      (q (x' - φ (N x')) : ℝ≥0∞)) = S
    unfold OMA.S_arxiv_2109_14504.sectionRadius
    refine iSup₂_le fun x hx => ?_
    have hNx : N x = 0 := LinearMap.mem_ker.mp hx.2
    have hNnx : N (-x) = 0 := by rw [map_neg, hNx, neg_zero]
    have h1 : (q (x - φ (N x)) : ℝ≥0∞) ≤ S := hS ▸
      le_iSup₂ (f := fun x' (_ : x' ∈ K) => (q (x' - φ (N x')) : ℝ≥0∞)) x hx.1
    have h2 : (q (-x - φ (N (-x))) : ℝ≥0∞) ≤ S := hS ▸
      le_iSup₂ (f := fun x' (_ : x' ∈ K) => (q (x' - φ (N x')) : ℝ≥0∞)) (-x) (hsym x hx.1)
    rw [hNx] at h1
    rw [hNnx] at h2
    have h3 : 2 * q x ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := by
      have e : (2:ℝ) • x = (x - φ 0) + -(-x - φ 0) := by module
      calc 2 * q x = q ((2:ℝ) • x) := by rw [hhom, Real.nnnorm_ofNat]
        _ ≤ CX * (q (x - φ 0) + q (-(-x - φ 0))) := by rw [e]; exact htri _ _
        _ = CX * (q (x - φ 0) + q (-x - φ 0)) := by rw [hneg]
    have h4 : (2 : ℝ≥0∞) * q x ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := by exact_mod_cast h3
    have h5 : (2 : ℝ≥0∞) * q x ≤ 2 * (CX * S) := by
      calc (2 : ℝ≥0∞) * q x ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := h4
        _ ≤ CX * (S + S) := by gcongr
        _ = 2 * (CX * S) := by ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h5
  · classical
    unfold OMA.S_arxiv_2109_14504.recoveryError
    let φ : OMA.S_arxiv_2109_14504.V n → OMA.S_arxiv_2109_14504.V m :=
      fun y => if h : ∃ x' ∈ K, N x' = y then h.choose else 0
    refine (iInf_le _ φ).trans ?_
    refine iSup₂_le fun x hxK => ?_
    have hex : ∃ x' ∈ K, N x' = N x := ⟨x, hxK, rfl⟩
    have hφ : φ (N x) = hex.choose := dif_pos hex
    obtain ⟨hx'K, hx'N⟩ := hex.choose_spec
    obtain ⟨z, hzK, hz⟩ := hadd x hxK (-hex.choose) (hsym _ hx'K)
    have hCK2 : (2:ℝ) ≤ CK := by exact_mod_cast hCK
    have hCK0 : (CK : ℝ) ≠ 0 := (lt_of_lt_of_le two_pos hCK2).ne'
    have hNz : N z = 0 := by
      have h : (CK:ℝ) • N z = 0 := by
        rw [← map_smul, ← hz, map_add, map_neg, hx'N, add_neg_cancel]
      exact (smul_eq_zero.mp h).resolve_left hCK0
    have hzle : (q z : ℝ≥0∞) ≤ OMA.S_arxiv_2109_14504.sectionRadius K N q :=
      le_iSup₂ (f := fun x' (_ : x' ∈ K ∩ (N.ker : Set (OMA.S_arxiv_2109_14504.V m))) =>
        (q x' : ℝ≥0∞)) z ⟨hzK, LinearMap.mem_ker.mpr hNz⟩
    have hnCK : ‖(CK:ℝ)‖₊ = CK := NNReal.eq (Real.norm_of_nonneg CK.coe_nonneg)
    have he : q (x - φ (N x)) = CK * q z := by
      rw [hφ, sub_eq_add_neg, hz, hhom, hnCK]
    rw [he, ENNReal.coe_mul]
    gcongr
