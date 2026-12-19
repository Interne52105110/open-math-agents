import OMAStatements.S_mo_429513
import Mathlib

/-!
Splits and wedges always dominate their summands: compose the inclusion of `A` with the
projection (or the collapse of the wedge onto `A`). Conversely, let `X ≃ₕ D` with `D` discrete
and `f g` with `f ∘ g ≃ id`. Then `g' = ψ ∘ g : A → D` satisfies `g' ∘ f' ∘ g' = g'` because
homotopic maps into a discrete space are equal. With `E = range g'`, the space `D` is homotopy
equivalent to the wedge of `A` with the discrete space `(D \ E) ∪ {g' a₀}`. The homotopy on the
wedge is built on `I × (A ⊕ B)` and descends since `I` is locally compact. The two-point
discrete space is an example, and it is not homotopy equivalent to a preconnected space.
-/

open ContinuousMap in
theorem OMA.solution : type_of% @OMA.S_mo_429513.main := by
  have key0 : ∀ (X A : Type) [TopologicalSpace X] [TopologicalSpace A], Nonempty X →
      OMA.S_mo_429513.DiscreteHomotopyType X →
      (OMA.S_mo_429513.DominatedBy A X → OMA.S_mo_429513.WedgeSplit A X) ∧
      (OMA.S_mo_429513.DominatedBy A X ↔
        OMA.S_mo_429513.ProductSplit A X ∨ OMA.S_mo_429513.WedgeSplit A X) := by
    intro X A _ _ hX hdisc
    classical
    have back : OMA.S_mo_429513.ProductSplit A X ∨ OMA.S_mo_429513.WedgeSplit A X →
        OMA.S_mo_429513.DominatedBy A X := by
      rintro (⟨B, ⟨b0⟩, ⟨φ⟩⟩ | ⟨B, a, b, ⟨φ⟩⟩)
      · let i : C(A, A × B) := ⟨fun x => (x, b0), continuous_id.prodMk continuous_const⟩
        have h := (Homotopic.refl (ContinuousMap.fst : C(A × B, A))).comp
          (φ.right_inv.comp (Homotopic.refl i))
        have e : (ContinuousMap.fst : C(A × B, A)).comp ((ContinuousMap.id _).comp i) =
            ContinuousMap.id A := ContinuousMap.ext fun _ => rfl
        rw [e] at h
        exact ⟨ContinuousMap.fst.comp φ.toFun, φ.invFun.comp i, h⟩
      · let c : C(OMA.S_mo_429513.Wedge a b, A) :=
          ⟨Quot.lift (Sum.elim id (fun _ => a)) (by rintro s t ⟨rfl, rfl⟩; rfl),
            continuous_quot_lift _ (continuous_id.sumElim continuous_const)⟩
        let i : C(A, OMA.S_mo_429513.Wedge a b) :=
          ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
        have h := (Homotopic.refl c).comp (φ.right_inv.comp (Homotopic.refl i))
        have e : c.comp ((ContinuousMap.id _).comp i) = ContinuousMap.id A :=
          ContinuousMap.ext fun _ => rfl
        rw [e] at h
        exact ⟨c.comp φ.toFun, φ.invFun.comp i, h⟩
    have fwd : OMA.S_mo_429513.DominatedBy A X → OMA.S_mo_429513.WedgeSplit A X := by
      rintro ⟨f, g, hfg⟩
      obtain ⟨D, hD, ⟨ψ⟩⟩ := hdisc
      let f' : C(D, A) := f.comp ψ.invFun
      let g' : C(A, D) := ψ.toFun.comp g
      have hfg' : (f'.comp g').Homotopic (ContinuousMap.id A) := by
        have h1 := (Homotopic.refl f).comp (ψ.left_inv.comp (Homotopic.refl g))
        rw [ContinuousMap.id_comp] at h1
        exact h1.trans hfg
      have disc : ∀ (u v : C(A, D)), u.Homotopic v → u = v := by
        rintro u v ⟨F⟩
        ext x
        have hc : Continuous fun t : unitInterval => F (t, x) :=
          F.continuous.comp (continuous_id.prodMk continuous_const)
        have h01 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
          hc (x := 0) (y := 1)
        rw [F.apply_zero, F.apply_one] at h01
        exact h01
      have hgfg : ∀ a, g' (f' (g' a)) = g' a := by
        have h2 := disc _ _ ((Homotopic.refl g').comp hfg')
        intro a
        exact DFunLike.congr_fun h2 a
      obtain ⟨Hh⟩ := hfg'
      let a0 : A := f hX.some
      let P : D → Prop := fun d => d ∉ Set.range g' ∨ d = g' a0
      let b : Subtype P := ⟨g' a0, Or.inr rfl⟩
      let mk : A ⊕ Subtype P → OMA.S_mo_429513.Wedge a0 b := Quot.mk _
      let Ψ : C(OMA.S_mo_429513.Wedge a0 b, D) :=
        ⟨Quot.lift (Sum.elim g' Subtype.val) (by rintro s t ⟨rfl, rfl⟩; rfl),
          continuous_quot_lift _ (g'.continuous.sumElim continuous_subtype_val)⟩
      let Φ : C(D, OMA.S_mo_429513.Wedge a0 b) :=
        ⟨fun d => if h : d ∈ Set.range g' then mk (Sum.inl (f' d))
          else mk (Sum.inr ⟨d, Or.inl h⟩), continuous_of_discreteTopology⟩
      have hΦin : ∀ a, Φ (g' a) = mk (Sum.inl (f' (g' a))) := by
        intro a
        show (if h : g' a ∈ Set.range g' then mk (Sum.inl (f' (g' a)))
          else mk (Sum.inr ⟨g' a, Or.inl h⟩)) = _
        exact dif_pos ⟨a, rfl⟩
      have hΦout : ∀ d (h : d ∉ Set.range g'), Φ d = mk (Sum.inr ⟨d, Or.inl h⟩) := by
        intro d h
        show (if h : d ∈ Set.range g' then mk (Sum.inl (f' d))
          else mk (Sum.inr ⟨d, Or.inl h⟩)) = _
        exact dif_neg h
      have hΨl : ∀ a, Ψ (mk (Sum.inl a)) = g' a := fun _ => rfl
      have hΨr : ∀ d, Ψ (mk (Sum.inr d)) = d.1 := fun _ => rfl
      have hΨΦ : Ψ.comp Φ = ContinuousMap.id D := by
        ext d
        show Ψ (Φ d) = d
        by_cases h : d ∈ Set.range g'
        · obtain ⟨a, rfl⟩ := h
          rw [hΦin, hΨl, hgfg]
        · rw [hΦout d h, hΨr]
      -- the homotopy on the wedge
      have hk1 : Continuous (fun q : unitInterval × A => mk (Sum.inl (Hh q))) :=
        continuous_quot_mk.comp (continuous_inl.comp Hh.continuous)
      have hk2 : Continuous (fun q : unitInterval × Subtype P =>
          if q.2.1 ∈ Set.range g' then mk (Sum.inl (Hh (q.1, a0))) else mk (Sum.inr q.2)) := by
        refine continuous_prod_of_discrete_right.mpr fun d => ?_
        show Continuous fun t : unitInterval =>
          if d.1 ∈ Set.range g' then mk (Sum.inl (Hh (t, a0))) else mk (Sum.inr d)
        exact continuous_if_const _ (fun _ => continuous_quot_mk.comp (continuous_inl.comp
          (Hh.continuous.comp (continuous_id.prodMk continuous_const)))) (fun _ => continuous_const)
      let k : unitInterval × (A ⊕ Subtype P) → OMA.S_mo_429513.Wedge a0 b := fun p =>
        Sum.elim (fun q : unitInterval × A => mk (Sum.inl (Hh q)))
          (fun q : unitInterval × Subtype P =>
            if q.2.1 ∈ Set.range g' then mk (Sum.inl (Hh (q.1, a0))) else mk (Sum.inr q.2))
          (Homeomorph.prodSumDistrib p)
      have hk : Continuous k := (hk1.sumElim hk2).comp Homeomorph.prodSumDistrib.continuous
      have hb : (b : D) ∈ Set.range g' := ⟨a0, rfl⟩
      have hresp : ∀ t : unitInterval, ∀ s s', OMA.S_mo_429513.wedgeRel a0 b s s' →
          k (t, s) = k (t, s') := by
        rintro t s s' ⟨rfl, rfl⟩
        show mk (Sum.inl (Hh (t, a0))) = if (b : D) ∈ Set.range g' then
          mk (Sum.inl (Hh (t, a0))) else mk (Sum.inr b)
        rw [if_pos hb]
      let Kf : unitInterval × OMA.S_mo_429513.Wedge a0 b → OMA.S_mo_429513.Wedge a0 b :=
        fun p => Quot.lift (fun s => k (p.1, s)) (hresp p.1) p.2
      have hKc : Continuous Kf :=
        isQuotientMap_quot_mk.continuous_lift_prod_right (hk.congr fun _ => rfl)
      have hright : (Φ.comp Ψ).Homotopic (ContinuousMap.id (OMA.S_mo_429513.Wedge a0 b)) := by
        refine ⟨⟨⟨Kf, hKc⟩, ?_, ?_⟩⟩
        · rintro ⟨a | ⟨d, hd⟩⟩
          · show mk (Sum.inl (Hh (0, a))) = Φ (g' a)
            exact (congrArg (fun z => mk (Sum.inl z)) (Hh.apply_zero a)).trans (hΦin a).symm
          · show (if d ∈ Set.range g' then mk (Sum.inl (Hh (0, a0)))
              else mk (Sum.inr ⟨d, hd⟩)) = Φ d
            by_cases h : d ∈ Set.range g'
            · have hd' : d = g' a0 := hd.resolve_left (not_not.mpr h)
              subst hd'
              rw [if_pos h, hΦin a0]
              exact congrArg (fun z => mk (Sum.inl z)) (Hh.apply_zero a0)
            · rw [if_neg h, hΦout d h]
        · rintro ⟨a | ⟨d, hd⟩⟩
          · show mk (Sum.inl (Hh (1, a))) = mk (Sum.inl a)
            exact congrArg (fun z => mk (Sum.inl z)) (Hh.apply_one a)
          · show (if d ∈ Set.range g' then mk (Sum.inl (Hh (1, a0)))
              else mk (Sum.inr ⟨d, hd⟩)) = mk (Sum.inr ⟨d, hd⟩)
            by_cases h : d ∈ Set.range g'
            · have hd' : d = g' a0 := hd.resolve_left (not_not.mpr h)
              subst hd'
              rw [if_pos h]
              exact (congrArg (fun z => mk (Sum.inl z)) (Hh.apply_one a0)).trans
                (Quot.sound (And.intro rfl rfl))
            · rw [if_neg h]
      have hleft : (Ψ.comp Φ).Homotopic (ContinuousMap.id D) := by
        rw [hΨΦ]
      let Ω : ContinuousMap.HomotopyEquiv D (OMA.S_mo_429513.Wedge a0 b) := ⟨Φ, Ψ, hleft, hright⟩
      exact ⟨TopCat.of (Subtype P), a0, b, ⟨ψ.trans Ω⟩⟩
    exact ⟨fwd, ⟨fun h => Or.inr (fwd h), back⟩⟩
  refine ⟨⟨TopCat.of Bool, ?_, ?_⟩, ?_⟩
  · have hdB : OMA.S_mo_429513.DiscreteHomotopyType (TopCat.of Bool) :=
      ⟨TopCat.of Bool, inferInstanceAs (DiscreteTopology Bool),
        ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
    intro A _
    exact (key0 (TopCat.of Bool) A ⟨true⟩ hdB).2
  · have hdB' : DiscreteTopology (TopCat.of Bool) := inferInstanceAs (DiscreteTopology Bool)
    rintro Y hY ⟨φ⟩
    obtain ⟨F⟩ := φ.left_inv
    have hid : ∀ x : TopCat.of Bool, φ.invFun (φ.toFun x) = x := by
      intro x
      have hc : Continuous fun t : unitInterval => F (t, x) :=
        F.continuous.comp (continuous_id.prodMk continuous_const)
      have h01 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        hc (x := 0) (y := 1)
      rw [F.apply_zero, F.apply_one] at h01
      exact h01
    have hconst := PreconnectedSpace.constant hY φ.invFun.continuous
      (x := φ.toFun true) (y := φ.toFun false)
    rw [hid, hid] at hconst
    exact Bool.noConfusion hconst
  · intro X A _ _ hX hdisc
    classical
    have back : OMA.S_mo_429513.ProductSplit A X ∨ OMA.S_mo_429513.WedgeSplit A X →
        OMA.S_mo_429513.DominatedBy A X := by
      rintro (⟨B, ⟨b0⟩, ⟨φ⟩⟩ | ⟨B, a, b, ⟨φ⟩⟩)
      · let i : C(A, A × B) := ⟨fun x => (x, b0), continuous_id.prodMk continuous_const⟩
        have h := (Homotopic.refl (ContinuousMap.fst : C(A × B, A))).comp
          (φ.right_inv.comp (Homotopic.refl i))
        have e : (ContinuousMap.fst : C(A × B, A)).comp ((ContinuousMap.id _).comp i) =
            ContinuousMap.id A := ContinuousMap.ext fun _ => rfl
        rw [e] at h
        exact ⟨ContinuousMap.fst.comp φ.toFun, φ.invFun.comp i, h⟩
      · let c : C(OMA.S_mo_429513.Wedge a b, A) :=
          ⟨Quot.lift (Sum.elim id (fun _ => a)) (by rintro s t ⟨rfl, rfl⟩; rfl),
            continuous_quot_lift _ (continuous_id.sumElim continuous_const)⟩
        let i : C(A, OMA.S_mo_429513.Wedge a b) :=
          ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
        have h := (Homotopic.refl c).comp (φ.right_inv.comp (Homotopic.refl i))
        have e : c.comp ((ContinuousMap.id _).comp i) = ContinuousMap.id A :=
          ContinuousMap.ext fun _ => rfl
        rw [e] at h
        exact ⟨c.comp φ.toFun, φ.invFun.comp i, h⟩
    have fwd : OMA.S_mo_429513.DominatedBy A X → OMA.S_mo_429513.WedgeSplit A X := by
      rintro ⟨f, g, hfg⟩
      obtain ⟨D, hD, ⟨ψ⟩⟩ := hdisc
      let f' : C(D, A) := f.comp ψ.invFun
      let g' : C(A, D) := ψ.toFun.comp g
      have hfg' : (f'.comp g').Homotopic (ContinuousMap.id A) := by
        have h1 := (Homotopic.refl f).comp (ψ.left_inv.comp (Homotopic.refl g))
        rw [ContinuousMap.id_comp] at h1
        exact h1.trans hfg
      have disc : ∀ (u v : C(A, D)), u.Homotopic v → u = v := by
        rintro u v ⟨F⟩
        ext x
        have hc : Continuous fun t : unitInterval => F (t, x) :=
          F.continuous.comp (continuous_id.prodMk continuous_const)
        have h01 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
          hc (x := 0) (y := 1)
        rw [F.apply_zero, F.apply_one] at h01
        exact h01
      have hgfg : ∀ a, g' (f' (g' a)) = g' a := by
        have h2 := disc _ _ ((Homotopic.refl g').comp hfg')
        intro a
        exact DFunLike.congr_fun h2 a
      obtain ⟨Hh⟩ := hfg'
      let a0 : A := f hX.some
      let P : D → Prop := fun d => d ∉ Set.range g' ∨ d = g' a0
      let b : Subtype P := ⟨g' a0, Or.inr rfl⟩
      let mk : A ⊕ Subtype P → OMA.S_mo_429513.Wedge a0 b := Quot.mk _
      let Ψ : C(OMA.S_mo_429513.Wedge a0 b, D) :=
        ⟨Quot.lift (Sum.elim g' Subtype.val) (by rintro s t ⟨rfl, rfl⟩; rfl),
          continuous_quot_lift _ (g'.continuous.sumElim continuous_subtype_val)⟩
      let Φ : C(D, OMA.S_mo_429513.Wedge a0 b) :=
        ⟨fun d => if h : d ∈ Set.range g' then mk (Sum.inl (f' d))
          else mk (Sum.inr ⟨d, Or.inl h⟩), continuous_of_discreteTopology⟩
      have hΦin : ∀ a, Φ (g' a) = mk (Sum.inl (f' (g' a))) := by
        intro a
        show (if h : g' a ∈ Set.range g' then mk (Sum.inl (f' (g' a)))
          else mk (Sum.inr ⟨g' a, Or.inl h⟩)) = _
        exact dif_pos ⟨a, rfl⟩
      have hΦout : ∀ d (h : d ∉ Set.range g'), Φ d = mk (Sum.inr ⟨d, Or.inl h⟩) := by
        intro d h
        show (if h : d ∈ Set.range g' then mk (Sum.inl (f' d))
          else mk (Sum.inr ⟨d, Or.inl h⟩)) = _
        exact dif_neg h
      have hΨl : ∀ a, Ψ (mk (Sum.inl a)) = g' a := fun _ => rfl
      have hΨr : ∀ d, Ψ (mk (Sum.inr d)) = d.1 := fun _ => rfl
      have hΨΦ : Ψ.comp Φ = ContinuousMap.id D := by
        ext d
        show Ψ (Φ d) = d
        by_cases h : d ∈ Set.range g'
        · obtain ⟨a, rfl⟩ := h
          rw [hΦin, hΨl, hgfg]
        · rw [hΦout d h, hΨr]
      -- the homotopy on the wedge
      have hk1 : Continuous (fun q : unitInterval × A => mk (Sum.inl (Hh q))) :=
        continuous_quot_mk.comp (continuous_inl.comp Hh.continuous)
      have hk2 : Continuous (fun q : unitInterval × Subtype P =>
          if q.2.1 ∈ Set.range g' then mk (Sum.inl (Hh (q.1, a0))) else mk (Sum.inr q.2)) := by
        refine continuous_prod_of_discrete_right.mpr fun d => ?_
        show Continuous fun t : unitInterval =>
          if d.1 ∈ Set.range g' then mk (Sum.inl (Hh (t, a0))) else mk (Sum.inr d)
        exact continuous_if_const _ (fun _ => continuous_quot_mk.comp (continuous_inl.comp
          (Hh.continuous.comp (continuous_id.prodMk continuous_const)))) (fun _ => continuous_const)
      let k : unitInterval × (A ⊕ Subtype P) → OMA.S_mo_429513.Wedge a0 b := fun p =>
        Sum.elim (fun q : unitInterval × A => mk (Sum.inl (Hh q)))
          (fun q : unitInterval × Subtype P =>
            if q.2.1 ∈ Set.range g' then mk (Sum.inl (Hh (q.1, a0))) else mk (Sum.inr q.2))
          (Homeomorph.prodSumDistrib p)
      have hk : Continuous k := (hk1.sumElim hk2).comp Homeomorph.prodSumDistrib.continuous
      have hb : (b : D) ∈ Set.range g' := ⟨a0, rfl⟩
      have hresp : ∀ t : unitInterval, ∀ s s', OMA.S_mo_429513.wedgeRel a0 b s s' →
          k (t, s) = k (t, s') := by
        rintro t s s' ⟨rfl, rfl⟩
        show mk (Sum.inl (Hh (t, a0))) = if (b : D) ∈ Set.range g' then
          mk (Sum.inl (Hh (t, a0))) else mk (Sum.inr b)
        rw [if_pos hb]
      let Kf : unitInterval × OMA.S_mo_429513.Wedge a0 b → OMA.S_mo_429513.Wedge a0 b :=
        fun p => Quot.lift (fun s => k (p.1, s)) (hresp p.1) p.2
      have hKc : Continuous Kf :=
        isQuotientMap_quot_mk.continuous_lift_prod_right (hk.congr fun _ => rfl)
      have hright : (Φ.comp Ψ).Homotopic (ContinuousMap.id (OMA.S_mo_429513.Wedge a0 b)) := by
        refine ⟨⟨⟨Kf, hKc⟩, ?_, ?_⟩⟩
        · rintro ⟨a | ⟨d, hd⟩⟩
          · show mk (Sum.inl (Hh (0, a))) = Φ (g' a)
            exact (congrArg (fun z => mk (Sum.inl z)) (Hh.apply_zero a)).trans (hΦin a).symm
          · show (if d ∈ Set.range g' then mk (Sum.inl (Hh (0, a0)))
              else mk (Sum.inr ⟨d, hd⟩)) = Φ d
            by_cases h : d ∈ Set.range g'
            · have hd' : d = g' a0 := hd.resolve_left (not_not.mpr h)
              subst hd'
              rw [if_pos h, hΦin a0]
              exact congrArg (fun z => mk (Sum.inl z)) (Hh.apply_zero a0)
            · rw [if_neg h, hΦout d h]
        · rintro ⟨a | ⟨d, hd⟩⟩
          · show mk (Sum.inl (Hh (1, a))) = mk (Sum.inl a)
            exact congrArg (fun z => mk (Sum.inl z)) (Hh.apply_one a)
          · show (if d ∈ Set.range g' then mk (Sum.inl (Hh (1, a0)))
              else mk (Sum.inr ⟨d, hd⟩)) = mk (Sum.inr ⟨d, hd⟩)
            by_cases h : d ∈ Set.range g'
            · have hd' : d = g' a0 := hd.resolve_left (not_not.mpr h)
              subst hd'
              rw [if_pos h]
              exact (congrArg (fun z => mk (Sum.inl z)) (Hh.apply_one a0)).trans
                (Quot.sound (And.intro rfl rfl))
            · rw [if_neg h]
      have hleft : (Ψ.comp Φ).Homotopic (ContinuousMap.id D) := by
        rw [hΨΦ]
      let Ω : ContinuousMap.HomotopyEquiv D (OMA.S_mo_429513.Wedge a0 b) := ⟨Φ, Ψ, hleft, hright⟩
      exact ⟨TopCat.of (Subtype P), a0, b, ⟨ψ.trans Ω⟩⟩
    exact ⟨fwd, ⟨fun h => Or.inr (fwd h), back⟩⟩
