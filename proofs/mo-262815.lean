import OMAStatements.S_mo_262815
import Mathlib

/-!
The two arrow equations are the two coordinates of the cycle condition.
Changes likewise describe boundaries, so both maps descend to quotients.
-/

open OMA.S_mo_262815 in
theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  have cyc (T : Window) (x : Descent T) : differential T (forgetData x) = 0 := by
    simp only [differential, forgetData, AddMonoidHom.sub_apply, Prod.mk_eq_zero]
    exact ⟨sub_eq_zero.mpr (sub_eq_iff_eq_add.mpr
      (x.iso.target.symm.trans (add_comm _ _))), sub_eq_zero.mpr x.coherence⟩
  have back (T : Window) (z : Raw T) (h : differential T z = 0) :
      ∃ x : Descent T, forgetData x = z := by
    simp only [differential, AddMonoidHom.sub_apply, Prod.mk_eq_zero, sub_eq_zero] at h
    refine ⟨⟨z.1, ⟨z.2, ?_⟩, h.2⟩, rfl⟩
    rw [← h.1]
    abel
  have changeRel (T : Window) (x y : Raw T) :
      Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
    constructor
    · rintro ⟨⟨u, ⟨v, h⟩, k⟩⟩
      change x.2 + T.v₀ v = y.2 + T.v₁ v at k
      refine ⟨(u,v), ?_⟩
      apply Prod.ext
      · change y.1 - x.1 = T.u₀ u - T.u₁ u + T.d v
        rw [eq_sub_iff_add_eq.mpr h.symm]
        abel
      · change y.2 - x.2 = T.v₀ v - T.v₁ v
        rw [eq_sub_iff_add_eq.mpr k.symm]
        abel
    · rintro ⟨⟨u,v⟩, h⟩
      rw [sub_eq_iff_eq_add.mp h]
      refine ⟨⟨u, ⟨v, ?_⟩, ?_⟩⟩
      · change x.1 + T.u₀ u + T.d v = (T.u₀ u - T.u₁ u + T.d v + x.1) + T.u₁ u
        abel
      · change x.2 + T.v₀ v = (T.v₀ v - T.v₁ v + x.2) + T.v₁ v
        abel
  constructor
  · intro T
    refine ⟨?_, ?_, changeRel T⟩
    · intro t
      simp only [differential, boundary, map_add, T.squareB, T.naturality, T.squareA,
        zero_add, sub_self, Prod.mk_zero_zero]
    · intro z
      exact ⟨by rintro ⟨x, rfl⟩; exact cyc T x, back T z⟩
  intro J T r
  let f : (Σ i, Descent (T i)) → Σ i, Cycles (T i) :=
    fun x => ⟨x.1, ⟨forgetData x.2, cyc _ x.2⟩⟩
  let g : (Σ i, Cycles (T i)) → Σ i, Descent (T i) :=
    fun y => ⟨y.1, (back _ _ y.2.property).choose⟩
  have gf (x : Σ i, Descent (T i)) : g (f x) = x := by
    have inj (W : Window) : Function.Injective (@forgetData W) := by
      rintro ⟨b, ⟨a, h⟩, k⟩ ⟨c, ⟨d, l⟩, m⟩ e
      simp only [forgetData, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    exact congrArg (Sigma.mk x.1) (inj _ (back _ _ (cyc _ x.2)).choose_spec)
  have fg (y : Σ i, Cycles (T i)) : f (g y) = y :=
    congrArg (Sigma.mk y.1) (Subtype.ext (back _ _ y.2.property).choose_spec)
  have rel (x y) : descRel T r x y ↔ cohomRel T r (f x) (f y) := by
    simp only [descRel, cohomRel, f, changeRel]
  refine ⟨⟨Quot.map f (fun x y => (rel x y).mp),
    Quot.map g (fun x y h => (rel _ _).mpr (by rw [fg, fg]; exact h)), ?_, ?_⟩, ?_⟩
  · exact Quot.ind fun x => congrArg (Quot.mk _) (gf x)
  · exact Quot.ind fun y => congrArg (Quot.mk _) (fg y)
  · exact fun i x => ⟨cyc _ x, rfl⟩
