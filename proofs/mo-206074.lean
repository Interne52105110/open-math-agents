import OMAStatements.S_mo_206074
import Mathlib

/-!
Left invariance puts each averaged vector on the fixed line. Unitarity
determines its coefficient. Expand the trace in an orthonormal basis
and integrate each coordinate. Interlacing with zero forces the tail to vanish.
-/

open OMA.S_mo_206074 MeasureTheory in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_206074.main := by
  constructor
  · intro V _ _ _ K _ _ _ μ _ _ ρ hmul hu hint v hv hfix hs A
    let _ : CompleteSpace V := FiniteDimensional.complete ℂ V
    have avg (x : V) : (∫ k, ρ k x ∂μ) = ⟪v, x⟫_ℂ • v := by
      have fixed (g : K) : ρ g (∫ k, ρ k x ∂μ) = ∫ k, ρ k x ∂μ := by
        rw [← (ρ g).integral_comp_comm (hint x)]
        simpa only [hmul, ContinuousLinearMap.comp_apply] using
          (integral_mul_left_eq_self (μ := μ) (fun k => ρ k x) g)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hs _ fixed)
      have coeff : innerSL ℂ v (∫ k, ρ k x ∂μ) = ⟪v, x⟫_ℂ := by
        have eq (k : K) : innerSL ℂ v (ρ k x) = ⟪v, x⟫_ℂ := by
          rw [innerSL_apply_apply]
          simpa only [hfix] using hu k v x
        rw [← (innerSL ℂ v).integral_comp_comm (hint x)]
        simp_rw [eq]
        simp
      rw [← ha, innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at coeff
      simp at coeff
      rw [← ha, coeff]
    let b := stdOrthonormalBasis ℂ V
    simp_rw [LinearMap.trace_eq_sum_inner _ b]
    let L := fun i => (innerSL ℂ (b i)).comp A
    change (∫ k, ∑ i, L i (ρ k (b i)) ∂μ) = _
    rw [integral_finsetSum (f := fun i k => L i (ρ k (b i))) Finset.univ
      (fun i _ => (L i).integrable_comp (hint (b i)))]
    refine Eq.trans ?_ (b.sum_inner_mul_inner v (A v))
    apply Finset.sum_congr rfl
    intro i _
    rw [(L i).integral_comp_comm (hint (b i)), avg, map_smul]
    rfl
  · intro m _ lam _ hnn
    constructor
    · rintro ⟨mu, h, hz⟩ i hi
      let j : Fin (m - 1) := ⟨i.val - 1, by omega⟩
      have e : (⟨j.val + 1, by dsimp [j]; omega⟩ : Fin m) = i := by
        ext
        dsimp [j]
        omega
      have hl := (h j).1
      rw [e, hz] at hl
      exact le_antisymm hl (hnn i)
    · intro h
      exact ⟨fun _ => 0, fun i => ⟨(h ⟨i.val + 1, by omega⟩ (Nat.succ_pos i.val)).le, hnn _⟩, fun _ => rfl⟩
