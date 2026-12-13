import OMAStatements.S_mo_109695
import Mathlib

/-!
Finite levels have finite domains, and later levels are singletons.
A coherent family is a Boolean sequence, read at each successor stage.
Cantor’s inequality then bounds the successor cardinal.
-/

open OMA.S_mo_109695 in
theorem OMA.solution : type_of% @OMA.S_mo_109695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β h f hf hβ x
    exact hf (hβ.trans h) _
  · intro α _
    refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, ?_⟩
    have hf : Finite (TLevel α) := by
      rcases lt_or_ge α Ordinal.omega0 with h | h
      · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp h
        have hfin : Finite (Set.Iio (n : Ordinal.{0})) := by
          apply Cardinal.mk_lt_aleph0_iff.mp
          rw [Cardinal.mk_Iio_ordinal]
          simp
        unfold TLevel
        infer_instance
      · have : Subsingleton (TLevel α) := by
          constructor
          intro f g
          exact Subtype.ext (funext fun x => (f.property h x).trans (g.property h x).symm)
        infer_instance
    exact Cardinal.mk_lt_aleph0.trans (Order.lt_succ _)
  · let I := Set.Iio Ordinal.omega0.{0}
    let next (x : I) : I :=
      ⟨Order.succ x.val, Ordinal.isSuccLimit_omega0.succ_lt x.property⟩
    let read (s : InvLimitAtOmega) (x : I) : Bool :=
      (s.val (next x)).val ⟨x.val, Order.lt_succ x.val⟩
    let build (f : I → Bool) : InvLimitAtOmega :=
      ⟨fun b => ⟨fun x => f ⟨x.val, lt_trans (show x.val < b.val from x.property) (show b.val < Ordinal.omega0 from b.property)⟩,
        fun h => False.elim ((show b.val < Ordinal.omega0 from b.property).not_ge h)⟩, fun _ _ _ _ => rfl⟩
    have he : Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} := by
      let e : InvLimitAtOmega ≃ (I → Bool) :=
        { toFun := read
          invFun := build
          left_inv := by
            intro s
            apply Subtype.ext
            funext b
            apply Subtype.ext
            funext x
            let y : I := ⟨x.val, lt_trans (show x.val < b.val from x.property) (show b.val < Ordinal.omega0 from b.property)⟩
            exact (s.property (next y) b (Order.succ_le_iff.mpr (show x.val < b.val from x.property))
              ⟨x.val, Order.lt_succ x.val⟩).symm
          right_inv := fun _ => rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_arrow, Cardinal.mk_bool]
      simp [I, Cardinal.mk_Iio_ordinal]
    refine ⟨he, ?_⟩
    rw [he]
    exact Order.succ_le_iff.mpr (Cardinal.cantor _)
