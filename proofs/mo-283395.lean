import OMAStatements.S_mo_283395
import Mathlib

/-!
Reindex the fibers by evaluation. The inverse comparison is constant on
orbits as a map into the total space, and an invariant section is determined
by one value. For the subgroup cover use all translates of the quotient map.
-/

open OMA.S_mo_283395 in
theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  classical
  have cmp (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) :
      Function.Bijective (pullbackComparison D V z) := by
    let e := Equiv.ofBijective _ (D.eval_bij z)
    exact (Equiv.piCongrLeft (fun x : {x // D.f x = D.p z} => V.fiber x.val) e).symm.bijective
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G Z X Y _ _ D V
    let E := fun z => Equiv.ofBijective _ (cmp k G Z X Y D V z)
    let L (y : Y) (w : (pushforward D.f V).fiber y) (z : Z) (hz : D.p z = y) :
        (sumPullback D V).fiber z :=
      fun h => w ⟨h.val z, (D.hom_over _ h.property z).trans hz⟩
    let A : TotalSpace (sumPullback D V) → TotalSpace (pushforward D.f V) :=
      fun t => ⟨D.p t.1, (E t.1).symm t.2⟩
    have spec (y : Y) (w : (pushforward D.f V).fiber y) (z : Z) (hz : D.p z = y) :
        A ⟨z, L y w z hz⟩ = ⟨y, w⟩ := by
      subst y
      exact congrArg (Sigma.mk (D.p z)) ((E z).symm_apply_apply w)
    have sound : ∀ a b, (totalSetoid D V).r a b → A a = A b := by
      rintro ⟨z, v⟩ _ ⟨g, rfl⟩
      obtain ⟨w, rfl⟩ := (E z).surjective v
      exact (spec _ w z rfl).trans
        (spec _ w (D.act g z) ((D.p_orbit _ _).mpr ⟨g, rfl⟩).symm).symm
    let Φ : QuotientBundle D V → TotalSpace (pushforward D.f V) := Quotient.lift A sound
    have same (y : Y) (w : (pushforward D.f V).fiber y) (z t : Z)
        (hz : D.p z = y) (ht : D.p t = y) :
        (⟦⟨z, L y w z hz⟩⟧ : QuotientBundle D V) = ⟦⟨t, L y w t ht⟩⟧ := by
      obtain ⟨g, rfl⟩ := (D.p_orbit z t).mp (hz.trans ht.symm)
      exact Quotient.sound ⟨g, rfl⟩
    have rep (q : QuotientBundle D V) (b : TotalSpace (pushforward D.f V)) (hb : Φ q = b) :
        ∃ (z : Z) (hz : D.p z = b.1), q = ⟦⟨z, L b.1 b.2 z hz⟩⟧ := by
      subst b
      induction q using Quotient.inductionOn with
      | _ a =>
        obtain ⟨z, v⟩ := a
        obtain ⟨w, rfl⟩ := (E z).surjective v
        refine ⟨z, rfl, ?_⟩
        change (⟦⟨z, E z w⟩⟧ : QuotientBundle D V) =
          ⟦⟨z, E z ((E z).symm (E z w))⟩⟧
        rw [Equiv.symm_apply_apply]
    refine ⟨Φ, ⟨?_, ?_⟩, ?_, ?_, fun z w => spec _ w z rfl⟩
    · intro a b hab
      obtain ⟨z, hz, ha⟩ := rep a _ hab
      obtain ⟨t, ht, hb⟩ := rep b _ rfl
      exact ha.trans ((same _ _ z t hz ht).trans hb.symm)
    · rintro ⟨y, w⟩
      obtain ⟨z, hz⟩ := D.p_surj y
      exact ⟨⟦⟨z, L y w z hz⟩⟧, spec _ w z hz⟩
    · intro q
      exact Quotient.inductionOn q (fun _ => rfl)
    · intro z v
      exact ⟨(E z).symm v, rfl, (E z).apply_symm_apply v⟩
  · intro k G Z X Y _ _ D V z
    exact ⟨cmp k G Z X Y D V z, fun _ _ => rfl⟩
  · intro k G Z X Y _ _ D V y
    obtain ⟨z, rfl⟩ := D.p_surj y
    constructor
    · intro a b h
      exact (cmp k G Z X Y D V z).1
        (congrArg (fun s : invSections D V (D.p z) => s.val ⟨z, rfl⟩) h)
    · intro s
      obtain ⟨w, hw⟩ := (cmp k G Z X Y D V z).2 (s.val ⟨z, rfl⟩)
      refine ⟨w, Subtype.ext ?_⟩
      funext t
      obtain ⟨t, ht⟩ := t
      obtain ⟨g, rfl⟩ := (D.p_orbit z t).mp ht.symm
      exact (congrArg (fiberAct D V g z) hw).trans (s.property g ⟨z, rfl⟩).symm
  · intro G Z _ act one mul free H
    let S := subgroupOrbitSetoid act one mul H
    let T := groupOrbitSetoid act one mul
    let p := Quotient.mk T
    let f : Quotient S → Quotient T := Quotient.lift p (by
      rintro a b ⟨h, hh⟩
      exact Quotient.sound ⟨h.val, hh⟩)
    let u (g : G) (z : Z) := Quotient.mk S (act g z)
    have hover (g : G) (z : Z) : f (u g z) = p z :=
      Eq.symm (Quotient.sound ⟨g, rfl⟩)
    have inj (z : Z) (a b : G) (h : u a z = u b z) : u a = u b := by
      obtain ⟨r, hr⟩ : ∃ r : H, act r.val (act a z) = act b z := Quotient.exact h
      have he : b⁻¹ * (r.val * a) = 1 := free _ z (by
        rw [mul, mul, hr, ← mul, inv_mul_cancel, one])
      have hb : r.val * a = b := by
        simpa using congrArg (b * ·) he
      funext t
      exact Quotient.sound ⟨r, by rw [← mul, hb]⟩
    refine ⟨{ act := act, act_one := one, act_mul := mul, p := p, f := f
              p_surj := Quotient.mk_surjective
              p_orbit := fun _ _ => ⟨Quotient.exact, fun h => Quotient.sound h⟩
              HomSet := Set.range u
              hom_over := ?_
              hom_act_mem := ?_
              eval_bij := ?_ }, rfl, fun _ => rfl, fun _ => rfl⟩
    · rintro _ ⟨g, rfl⟩
      exact hover g
    · rintro _ ⟨a, rfl⟩ g
      exact ⟨a * g, funext fun z => congrArg (Quotient.mk S) (mul a g z)⟩
    · intro z
      constructor
      · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
        exact Subtype.ext (inj z a b (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨t, rfl⟩ := Quotient.mk_surjective x
        change p t = p z at hx
        obtain ⟨g, hg⟩ : ∃ g, act g z = t := Quotient.exact hx.symm
        exact ⟨⟨u g, g, rfl⟩, Subtype.ext (congrArg (Quotient.mk S) hg)⟩
