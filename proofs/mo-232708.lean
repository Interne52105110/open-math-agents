import OMAStatements.S_mo_232708
import Mathlib

/-!
Negativity excludes radical vectors. Restrict the given equivalence to the two
subspaces. The kernel of the flip is the coannihilator of the range, so
rank-nullity gives both dimension claims.
-/

open OMA.S_mo_232708 in
theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h hs hp hn
    constructor
    · apply eq_bot_iff.mpr
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_bot]
      by_contra hne
      have hh := hn x (by rw [hs, hx]; rfl) hne
      rw [hx] at hh
      exact (lt_irrefl (0 : K)) hh
    · intro v
      refine ⟨B h v / B h h, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self]
  · intro K _ A C _ _ _ _ _ _ p U W L hf hg hx hy
    let e : U ≃ₗ[K] W := {
      toFun := fun x => ⟨L x, hf x x.property⟩
      invFun := fun y => ⟨L.symm y, hg y y.property⟩
      left_inv := fun x => Subtype.ext (L.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (L.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (map_add L x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul L c x.val) }
    refine ⟨e.finrank_eq, fun x h h' => hx x h (fun y k => h' _ (hf y k)), ?_⟩
    intro y h h'
    have hz := hy _ (hg y h) (by rw [L.apply_symm_apply]; exact h')
    exact L.symm.injective (hz.trans (map_zero L.symm).symm)
  · intro K _ A B _ _ _ _ _ _ f
    have hc := Subspace.finrank_add_finrank_dualCoannihilator_eq
      (K := K) (V := B) (LinearMap.range f)
    rw [LinearMap.dualCoannihilator_range_eq_ker_flip] at hc
    have hr := f.finrank_range_add_finrank_ker
    have ha := (LinearMap.ker f).finrank_quotient_add_finrank
    have hb := (LinearMap.ker f.flip).finrank_quotient_add_finrank
    have hq : Module.finrank K (A ⧸ LinearMap.ker f) =
        Module.finrank K (B ⧸ LinearMap.ker f.flip) := by
      calc
        _ = Module.finrank K (LinearMap.range f) := Nat.add_right_cancel (ha.trans hr.symm)
        _ = _ := Nat.add_right_cancel (hc.trans hb.symm)
    refine ⟨hq, ?_⟩
    intro he
    rw [hq, he] at ha
    have hk : Module.finrank K (LinearMap.ker f) =
        Module.finrank K (LinearMap.ker f.flip) := Nat.add_left_cancel (ha.trans hb.symm)
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hk]
