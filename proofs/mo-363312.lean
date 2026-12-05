import OMAStatements.S_mo_363312
import Mathlib

/-!
The map sending a free simplex `(b, x, t)` to the fat simplex `(x, push b t)` respects the
relations and is continuous; its inverse sends `(x, t)` to `(id, x, t)`. Both compositions are
the identity on representatives, using the relation with `a = id` and `push id = id`.
-/

open OMA.S_mo_363312 in
theorem OMA.solution : type_of% @OMA.S_mo_363312.main := by
  intro X
  have push_id : ∀ {p : ℕ} (t : Delta p), push (OrderHom.id : OrdinalMap p p) t = t := by
    intro p t
    apply Subtype.ext
    funext j
    show (∑ i, if (i : Fin (p+1)) = j then t.val i else 0) = t.val j
    simp
  have push_comp : ∀ {p q r : ℕ} (f : OrdinalMap p q) (g : OrdinalMap q r) (t : Delta p),
      push (g.comp f) t = push g (push f t) := by
    intro p q r f g t
    apply Subtype.ext
    funext j
    show (∑ i, if g (f i) = j then t.val i else 0)
      = ∑ k, if g k = j then (∑ i, if f i = k then t.val i else 0) else 0
    have hk : ∀ k, (if g k = j then (∑ i, if f i = k then t.val i else 0) else 0)
        = ∑ i, if g k = j then (if f i = k then t.val i else 0) else 0 := fun k => by
      by_cases h : g k = j <;> simp [h]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (f i) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  have push_cont : ∀ {p q : ℕ} (f : OrdinalMap p q), Continuous (push f) := by
    intro p q f
    apply continuous_induced_rng.2
    show Continuous fun t : Delta p => fun j => ∑ i, if f i = j then t.val i else 0
    exact continuous_pi fun j => continuous_finsetSum _ fun i _ =>
      continuous_if_const _ (fun _ => (continuous_apply i).comp continuous_subtype_val)
        (fun _ => continuous_const)
  let φ : FreeCarrier X → Fat X := fun c =>
    Quot.mk _ ⟨c.2.1, c.2.2.2.1, push c.2.2.1.val c.2.2.2.2⟩
  let ψ : FatCarrier X → FreeReal X := fun c =>
    Quot.mk _ ⟨c.1, c.1, ⟨OrderHom.id, Function.surjective_id⟩, c.2.1, c.2.2⟩
  have hφ : ∀ c c', FreeRel X c c' → φ c = φ c' := by
    intro c c' hr
    cases hr with
    | @simplex r p q s g b hb c hc a ha h x t =>
      show Quot.mk (FatRel X) (⟨s, X.face a ha x, push c t⟩ : FatCarrier X)
        = Quot.mk _ ⟨q, x, push b (push g t)⟩
      rw [← push_comp, h, push_comp]
      exact Quot.sound (FatRel.face a ha x (push c t))
  have hψ : ∀ c c', FatRel X c c' → ψ c = ψ c' := by
    intro c c' hr
    cases hr with
    | @face s q a ha x t =>
      exact Quot.sound (FreeRel.simplex a OrderHom.id Function.surjective_id OrderHom.id
        Function.surjective_id a ha rfl x t)
  have hφc : Continuous φ := by
    refine continuous_sigma fun p => continuous_sigma fun q => continuous_sigma fun b => ?_
    show Continuous fun y : X.X q × Delta p => (Quot.mk (FatRel X) ⟨q, y.1, push b.val y.2⟩ : Fat X)
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_fst.prodMk ((push_cont b.val).comp continuous_snd)))
  have hψc : Continuous ψ := by
    refine continuous_sigma fun q => ?_
    show Continuous (Quot.mk (FreeRel X) ∘ Sigma.mk q ∘ Sigma.mk q ∘
      Sigma.mk (⟨OrderHom.id, Function.surjective_id⟩ : {b : OrdinalMap q q // Function.Surjective b}))
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_sigmaMk.comp continuous_sigmaMk))
  let e : FreeReal X ≃ₜ Fat X :=
    { toFun := Quot.lift φ hφ
      invFun := Quot.lift ψ hψ
      left_inv := by
        rintro ⟨⟨p, q, ⟨b, hb⟩, x, t⟩⟩
        show Quot.mk (FreeRel X)
          (⟨q, q, ⟨OrderHom.id, Function.surjective_id⟩, x, push b t⟩ : FreeCarrier X)
            = Quot.mk _ ⟨p, q, ⟨b, hb⟩, x, t⟩
        have r := FreeRel.simplex (X := X) b OrderHom.id Function.surjective_id b hb
          OrderHom.id Function.injective_id rfl x t
        rw [X.ident] at r
        exact (Quot.sound r).symm
      right_inv := by
        rintro ⟨⟨q, x, t⟩⟩
        show Quot.mk (FatRel X) (⟨q, x, push OrderHom.id t⟩ : FatCarrier X) = Quot.mk _ ⟨q, x, t⟩
        rw [push_id]
      continuous_toFun := continuous_quot_lift hφ hφc
      continuous_invFun := continuous_quot_lift hψ hψc }
  exact ⟨e, fun p q b hb x t => rfl⟩
