import OMAStatements.S_mo_432216
import Mathlib

/-!
Glue restrictions of partial sums to solve the difference equation in the tower.
This lets us remove the shifted component of a total cochain by a boundary.
Compatible cohomology classes give total cycles by choosing witnesses for
the boundaries of their successive differences.
-/

set_option maxHeartbeats 1600000 in
open OMA.S_mo_432216 in
theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  have ds (k : ℕ) (y : S.product.obj k) : ∃ x, S.delta k x = y := by
    let a : ℕ → S.X.obj k := fun n => ∑ i ∈ Finset.range n, (y i).val
    have ha (n : ℕ) : a (n+1) = a n + (y n).val := Finset.sum_range_succ _ _
    obtain ⟨b, hb, _⟩ := S.glue k (fun n => (S.restriction n).f k (a n)) (by
      intro n
      change (S.step n).f k ((S.restrictStage (n+1)).f k
        (S.restrictU.f k (a (n+1)))) = (S.restriction n).f k (a n)
      rw [S.step_res]
      change (S.restriction n).f k (a (n+1)) = _
      rw [ha, map_add, show (S.restriction n).f k (y n).val = 0 from (y n).property,
        add_zero])
    obtain ⟨c, hc⟩ := S.liftSection k b
    refine ⟨fun n => ⟨c - a n, ?_⟩, ?_⟩
    · change (S.restriction n).f k (c - a n) = 0
      rw [map_sub, sub_eq_zero]
      change (S.restrictStage n).f k (S.restrictU.f k c) = _
      rw [hc]
      exact hb n
    · funext n
      apply Subtype.ext
      change c - a n - (c - a (n+1)) = (y n).val
      rw [ha]
      abel
  have ai (k : ℕ) : Function.Injective (S.augmentation.f k) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : S.total.obj k => (z.1 0).val) h)
  have reduce (k : ℕ) (z : S.total.obj k) (hz : (S.total.d k z).2 = 0) :
      ∃ x : S.support.obj k, ∃ w : Previous S.total k,
        z - prevDiff S.total k w = S.augmentation.f k x := by
    obtain ⟨w, hw⟩ : ∃ w : Previous S.total k, (prevDiff S.total k w).2 = z.2 := by
      cases k with
      | zero => exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
      | succ k =>
        obtain ⟨v, hv⟩ := ds k z.2
        refine ⟨(v, 0), ?_⟩
        change S.delta k v - prevDiff S.product k 0 = _
        rw [map_zero, sub_zero, hv]
    let t := z - prevDiff S.total k w
    have ht : t.2 = 0 := sub_eq_zero.mpr hw.symm
    have hd : S.total.d k t = S.total.d k z := by
      dsimp only [t]
      rw [map_sub]
      have h : S.total.d k (prevDiff S.total k w) = 0 := by
        cases k with
        | zero => exact map_zero _
        | succ k => exact S.total.square k w
      rw [h, sub_zero]
    have he : S.delta k t.1 = 0 := by
      have h : (S.total.d k t).2 = 0 := hd ▸ hz
      change S.delta k t.1 - prevDiff S.product k t.2 = 0 at h
      rwa [ht, map_zero, sub_zero] at h
    have const (n : ℕ) : (t.1 n).val = (t.1 0).val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have e : t.1 n - (S.transition n).f k (t.1 (n+1)) = 0 := congrFun he n
        exact (congrArg Subtype.val (sub_eq_zero.mp e)).symm.trans ih
    have hx : S.restrictU.f k (t.1 0).val = 0 := by
      apply (S.glue k (fun _ => 0) (fun n => map_zero _)).unique
      · intro n
        rw [← const n]
        exact (t.1 n).property
      · intro n
        exact map_zero _
    refine ⟨⟨(t.1 0).val, hx⟩, w, Prod.ext ?_ ht⟩
    exact funext fun n => Subtype.ext (const n)
  have bd (C : OMA.S_mo_432216.Complex) (k : ℕ) (x : Cycles C k) :
      QuotientAddGroup.mk' (Boundaries C k) x = 0 ↔
        ∃ w, prevDiff C k w = x.val := by
    change QuotientAddGroup.mk x = (0 : H C k) ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    cases k with
    | zero =>
      change x ∈ (⊥ : AddSubgroup (Cycles C 0)) ↔ _
      constructor
      · intro h
        have e : x = 0 := h
        exact ⟨0, congrArg Subtype.val e.symm⟩
      · rintro ⟨w, hw⟩
        exact show x = 0 from Subtype.ext hw.symm
    | succ k => rfl
  have sur : Function.Surjective (Hmap S.augmentation q) := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (Boundaries S.total q) y
    have hz : S.total.d q z.val = 0 := z.property
    obtain ⟨x, w, hw⟩ := reduce q z.val (congrArg Prod.snd hz)
    have hx : S.support.d q x = 0 := by
      apply ai (q+1)
      rw [map_zero, S.augmentation.comm, ← hw, map_sub, hz]
      have h : S.total.d q (prevDiff S.total q w) = 0 := by
        cases q with
        | zero => exact map_zero _
        | succ k => exact S.total.square k w
      rw [h, sub_zero]
    let a : Cycles S.support q := ⟨x, hx⟩
    refine ⟨QuotientAddGroup.mk' _ a, ?_⟩
    change QuotientAddGroup.mk' (Boundaries S.total q) (cyclesMap S.augmentation q a) = _
    symm
    rw [← sub_eq_zero, ← map_sub, bd]
    refine ⟨w, ?_⟩
    change prevDiff S.total q w = z.val - S.augmentation.f q x
    rw [← hw, sub_sub_cancel]
  have inj : Function.Injective (Hmap S.augmentation q) := by
    intro a b hab
    apply sub_eq_zero.mp
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective (Boundaries S.support q) (a-b)
    rw [← hz]
    have h : QuotientAddGroup.mk' (Boundaries S.total q) (cyclesMap S.augmentation q z) = 0 := by
      change Hmap S.augmentation q (QuotientAddGroup.mk' _ z) = 0
      rw [hz, map_sub, hab, sub_self]
    obtain ⟨w, hw⟩ := (bd _ _ _).mp h
    apply (bd _ _ _).mpr
    change prevDiff S.total q w = S.augmentation.f q z.val at hw
    cases q with
    | zero =>
      refine ⟨0, ai 0 ?_⟩
      rw [← hw, map_zero]
      rfl
    | succ k =>
      change S.total.d k w = S.augmentation.f (k+1) z.val at hw
      obtain ⟨x, v, hv⟩ := reduce k w (congrArg Prod.snd hw)
      refine ⟨x, ai (k+1) ?_⟩
      change S.augmentation.f (k+1) (S.support.d k x) = _
      rw [S.augmentation.comm, ← hv]
      refine (map_sub (S.total.d k) w (prevDiff S.total k v)).trans ?_
      have h0 : S.total.d k (prevDiff S.total k v) = 0 := by
        cases k with
        | zero => exact map_zero _
        | succ k => exact S.total.square k v
      exact (congrArg (fun t : S.total.obj (k+1) => S.total.d k w - t) h0).trans
        ((sub_zero _).trans hw)
  let f := (S.edge q).comp (Hmap S.augmentation q)
  have comp (n : ℕ) (x : H S.support q) : f x n = Hmap (S.toStage n) q x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (Boundaries S.support q) x
    rfl
  have mem (x : H S.support q) : f x ∈ S.LimitH q := by
    change S.cohomologyDelta q (f x) = 0
    funext n
    change f x n - Hmap (S.transition n) q (f x (n+1)) = 0
    apply sub_eq_zero.mpr
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (Boundaries S.support q) x
    rfl
  refine ⟨⟨inj, sur⟩, f.codRestrict (S.LimitH q) mem, rfl, ?_, fun n => AddMonoidHom.ext (comp n)⟩
  intro y
  choose z hz using fun n => QuotientAddGroup.mk'_surjective (Boundaries (S.stage n) q) (y.val n)
  let a : S.product.obj q := fun n => (z n).val
  have diff (n : ℕ) : ∃ v, prevDiff (S.stage n) q v = S.delta q a n := by
    apply (bd (S.stage n) q (z n - cyclesMap (S.transition n) q (z (n+1)))).mp
    rw [map_sub, hz]
    change y.val n - Hmap (S.transition n) q (QuotientAddGroup.mk' _ (z (n+1))) = 0
    rw [hz]
    exact congrFun (show S.cohomologyDelta q y.val = 0 from y.property) n
  choose v hv using diff
  obtain ⟨b, hb⟩ : ∃ b, prevDiff S.product q b = S.delta q a := by
    cases q with
    | zero => exact ⟨0, funext fun n => hv n⟩
    | succ k => exact ⟨v, funext fun n => hv n⟩
  have hc : S.total.d q (a,b) = 0 := by
    apply Prod.ext
    · exact funext fun n => (z n).property
    · exact sub_eq_zero.mpr hb.symm
  obtain ⟨x, hx⟩ := sur (QuotientAddGroup.mk' (Boundaries S.total q) ⟨(a,b), hc⟩)
  refine ⟨x, Subtype.ext ?_⟩
  change S.edge q (Hmap S.augmentation q x) = y.val
  rw [hx]
  exact funext hz
