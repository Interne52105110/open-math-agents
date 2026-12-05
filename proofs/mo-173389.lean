import OMAStatements.S_mo_173389
import Mathlib

/-!
The averaging operator S = sum over g of L g maps onto the invariants: its range is contained in
the invariants because L h composed with S is S (reindex the sum), and every invariant v equals
S applied to v divided by the group order. The rank of the matrix of S equals the dimension of
its range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173389.main := by
  intro n d k act keep ι _ _ b L
  set S := ∑ g, L g with hS
  have hmul : ∀ g h, L (g * h) = (L g).comp (L h) := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    show (act (g * h)) (x : OMA.S_mo_173389.P d) = act g (act h (x : OMA.S_mo_173389.P d))
    rw [map_mul]
    rfl
  have hinv : ∀ h x, L h (S x) = S x := by
    intro h x
    rw [hS, LinearMap.sum_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _
      (fun g => by rw [show (Equiv.mulLeft h) g = h * g from rfl, hmul, LinearMap.comp_apply])
  have hrange : LinearMap.range S = ⨅ g, LinearMap.ker (L g - LinearMap.id) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_iInf]
      intro h
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact hinv h x
    · intro v hv
      rw [Submodule.mem_iInf] at hv
      have hfix : ∀ g, L g v = v := fun g => by
        have := hv g
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
      have hSv : S v = (Fintype.card (OMA.S_mo_173389.G n) : ℂ) • v := by
        rw [hS, LinearMap.sum_apply]
        simp only [hfix, Finset.sum_const, Finset.card_univ]
        rw [Nat.cast_smul_eq_nsmul]
      have hc : (Fintype.card (OMA.S_mo_173389.G n) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine ⟨(Fintype.card (OMA.S_mo_173389.G n) : ℂ)⁻¹ • v, ?_⟩
      rw [map_smul, hSv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hM : ∑ g, LinearMap.toMatrix b b (L g) = LinearMap.toMatrix b b S := by
    rw [hS, map_sum]
  rw [hM, Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix, hrange]
