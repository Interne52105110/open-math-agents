import OMAStatements.S_mo_372161
import Mathlib

/-!
At nonzero affine coordinates, constant sections realize every triple.
Translate by each off-diagonal matrix unit to detect the opposite entry.
At the other points only the diagonal remains. Rank-nullity gives both dimensions.
-/

open OMA.S_mo_372161 in
theorem OMA.solution : type_of% @OMA.S_mo_372161.main := by
  have sur (x : ℂ) (hx : x ≠ 0) : Function.Surjective (affineEval x) := by
    rintro ⟨a,b,c⟩
    refine ⟨(![a,0,0,0], ![b,0,0], ![c / x,0,0]), ?_⟩
    simp [affineEval, diagAt, evalPoly, Fin.sum_univ_succ]
    field_simp
  have dim : Module.finrank ℂ Sections = 10 := by
    simp [Sections, Module.finrank_prod]
  refine ⟨?_, ?_, ?_⟩
  · intro x u
    rw [vanishing, LinearMap.mem_ker]
    constructor
    · intro hu v hv
      simpa only [hitchinValue, map_add, hu, zero_add] using hv
    intro h
    have hu := h 0 (by simp [hitchinValue])
    rw [add_zero] at hu
    have diag (d : Sections →ₗ[ℂ] ℂ) (hd : evalFiber x = diagonal d) :
        evalFiber x u = 0 := by
      simp [hitchinValue, hd, diagonal] at hu
      simp [hd, diagonal, hu]
    cases x with
    | none => exact diag _ rfl
    | some z =>
      by_cases hz : z.val.1 = 0
      · exact diag (diagAt 0) (by simp [evalFiber, hz])
      have he : evalFiber (some z) = affineEval z.val.1 := by simp [evalFiber, hz]
      obtain ⟨v,hv⟩ := sur z.val.1 hz (0,1,0)
      obtain ⟨w,hw⟩ := sur z.val.1 hz (0,0,1)
      have h₁ := h v (by simp [hitchinValue, he, hv])
      have h₂ := h w (by simp [hitchinValue, he, hw])
      simp only [hitchinValue, map_add, he, hv, hw, Prod.fst_add, Prod.snd_add,
        add_zero] at hu h₁ h₂
      rw [he]
      generalize affineEval z.val.1 u = a at hu h₁ h₂ ⊢
      rcases a with ⟨a,b,c⟩
      change -a ^ 2 - b * c = 0 at hu
      change -a ^ 2 - (b + 1) * c = 0 at h₁
      change -a ^ 2 - b * (c + 1) = 0 at h₂
      have hb : b = 0 := by linear_combination hu - h₂
      have hc : c = 0 := by linear_combination hu - h₁
      simp [hb] at hu
      simp [hu, hb, hc]
  · have eq : vanishing q = (diagAt 0).ker := by
      ext u
      simp [vanishing, q, evalFiber, diagonal]
    have hs : Function.Surjective (diagAt 0) := by
      intro a
      exact ⟨(![a,0,0,0],0,0), by simp [diagAt, evalPoly, Fin.sum_univ_succ]⟩
    have h := (diagAt 0).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, dim] at h
    rw [eq]
    omega
  · have hs : Function.Surjective (evalFiber s) := by
      simpa [evalFiber, s] using sur 1 one_ne_zero
    have h := (evalFiber s).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, dim] at h
    have de : Module.finrank ℂ Entries = 3 := by simp [Entries, Module.finrank_prod]
    rw [de] at h
    unfold vanishing
    omega
