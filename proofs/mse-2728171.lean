import OMAStatements.S_mse_2728171
import Mathlib

/-!
Transport stalks along the chosen arrows, cancelling inverse pairs.
For the final example the empty action admits no map from a two-element action.
-/

open OMA.S_mse_2728171 in
theorem OMA.solution : type_of% @OMA.S_mse_2728171.main := by
  have cancel (G : SmallGroupoid) (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) :
      (∀ s, F.act (G.inv g) (F.act g s) = s) ∧ (∀ t, F.act g (F.act (G.inv g) t) = t) := by
    constructor
    · intro s
      rw [← F.act_comp, G.inv_comp, F.act_id]
    · intro s
      rw [← F.act_comp, G.comp_inv, F.act_id]
  refine ⟨cancel, ?_, ?_, ?_⟩
  · intro G o γ h
    have hi : G.inv (γ o) = G.id o := by
      calc
        _ = G.comp (G.inv (γ o)) (G.id o) := (G.comp_id _).symm
        _ = G.id o := by rw [← h, G.inv_comp, h]
    refine ⟨?_, ?_, ?_⟩
    · intro S
      have loop (g : G.Hom o o) : G.comp (G.inv (γ o)) (G.comp g (γ o)) = g := by
        rw [hi, h, G.comp_id, G.id_comp]
      refine ⟨⟨fun _ s => s, ?_⟩, ⟨fun _ s => s, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      · intro x y g s
        change S.act (G.comp (G.inv (γ o)) (G.comp g (γ o))) s = S.act g s
        exact congrArg (fun k : G.Hom o o => S.act k s) (loop g)
      · intro x y g s
        change S.act g s = S.act (G.comp (G.inv (γ o)) (G.comp g (γ o))) s
        exact congrArg (fun k : G.Hom o o => S.act k s) (loop g).symm
    · intro F
      refine ⟨⟨fun x s => F.act (γ x) s, ?_⟩, ⟨fun x s => F.act (G.inv (γ x)) s, ?_⟩,
        fun x => (cancel G F (γ x)).1, fun x => (cancel G F (γ x)).2⟩
      · intro x y g s
        change F.act (γ y) (F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) s) =
          F.act g (F.act (γ x) s)
        erw [F.act_comp, (cancel G F (γ y)).2, F.act_comp]
      · intro x y g s
        change F.act (G.inv (γ y)) (F.act g s) =
          F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F.act (G.inv (γ x)) s)
        rw [F.act_comp, F.act_comp, (cancel G F (γ x)).2]
    · intro A B
      let toV : GpdActionHom A B → GpdActionHom (resAction G o A) (resAction G o B) :=
        fun f => ⟨fun _ => f.app o, fun g s => f.equivar g s⟩
      let fromV : GpdActionHom (resAction G o A) (resAction G o B) → GpdActionHom A B :=
        fun f => ⟨fun x s => B.act (γ x) (f.app () (A.act (G.inv (γ x)) s)), by
          intro x y g s
          have e (k : G.Hom o o) (t : A.stalk o) :
              f.app () (A.act k t) = B.act k (f.app () t) := f.equivar k t
          have t := e (G.comp (G.inv (γ y)) (G.comp g (γ x))) (A.act (G.inv (γ x)) s)
          erw [A.act_comp, A.act_comp, (cancel G A (γ x)).2, B.act_comp, B.act_comp] at t
          erw [t, (cancel G B (γ y)).2]⟩
      have eqhom {H : SmallGroupoid} {U V : GpdAction H} (a b : GpdActionHom U V)
          (e : ∀ x s, a.app x s = b.app x s) : a = b := by
        have eq : a.app = b.app := funext fun x => funext (e x)
        cases a
        cases b
        cases eq
        rfl
      refine ⟨toV, fromV, ?_, ?_⟩
      · intro f
        apply eqhom
        intro x s
        change B.act (γ x) (f.app o (A.act (G.inv (γ x)) s)) = f.app x s
        erw [f.equivar, (cancel G B (γ x)).2]
      · intro f
        apply eqhom
        rintro ⟨⟩ s
        change B.act (γ o) (f.app () (A.act (G.inv (γ o)) s)) = f.app () s
        erw [hi, h, A.act_id, B.act_id]
  · intro G o S s
    have aux (H : SmallGroupoid) (x : H.Obj) (T : GpdAction H) (u : T.stalk x) :
        T.act (H.id x) u = u ∧
        (∀ a b : H.Hom x x, T.act a u = u → T.act b u = u → T.act (H.comp a b) u = u) ∧
        (∀ a : H.Hom x x, T.act a u = u → T.act (H.inv a) u = u) ∧
        (∀ a b : H.Hom x x, T.act a u = T.act b u ↔ T.act (H.comp (H.inv b) a) u = u) := by
      refine ⟨T.act_id x u, ?_, ?_, ?_⟩
      · intro a b ha hb
        rw [T.act_comp, hb, ha]
      · intro a ha
        exact (congrArg (T.act (H.inv a)) ha.symm).trans ((cancel H T a).1 u)
      · intro a b
        rw [T.act_comp]
        constructor
        · intro h
          rw [h]
          exact (cancel H T b).1 u
        · intro h
          exact ((cancel H T b).2 (T.act a u)).symm.trans (congrArg (T.act b) h)
    exact aux (VertexGroup G o) () S s
  · let G : SmallGroupoid := ⟨Bool, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => (),
      fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim .., fun _ _ _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
    let T (X : Type) : GpdAction G := ⟨fun _ => X, fun _ a => a, fun _ _ => rfl, fun _ _ _ => rfl⟩
    refine ⟨G, false, true, T Empty, T Bool, Bool.false_ne_true, ?_, ?_,
      ⟨false, true, Bool.false_ne_true, fun _ => rfl⟩, ?_⟩
    · intro a
      exact Empty.elim a
    · intro g _
      exact Subsingleton.elim (α := Unit) _ _
    · rintro ⟨_, ψ, _⟩
      exact Empty.elim (ψ.app false false)
