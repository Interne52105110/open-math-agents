import OMAStatements.S_mo_510202
import Mathlib

/-!
Identify each adjoint with the represented hom set by evaluation at the
identity. Compose the resulting identifications for uniqueness.
-/

open OMA.S_mo_510202 in
theorem OMA.solution : type_of% @OMA.S_mo_510202.main := by
  have adj : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u c : Ob) {Gc : Type} (actG : Hom u u → Gc → Gc)
      (toHom : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } → Hom u c)
      (ofHom : Hom u c → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ }),
      IsCategory Hom cid ccomp →
      IsEndModule Hom cid ccomp u actG →
      IsRightAdjointAt Hom ccomp u c actG toHom ofHom →
      ∃ (psi : Gc → Hom u c) (psiInv : Hom u c → Gc),
        (∀ g : Gc, psiInv (psi g) = g) ∧
        (∀ h : Hom u c, psi (psiInv h) = h) ∧
        IsEndModHom actG (homAct Hom ccomp u c) psi ∧
        IsEndModHom (homAct Hom ccomp u c) actG psiInv := by
    intro O H e c u v G a t s cat act h
    let F (g : G) : {φ : H u u → G // IsEndModHom (fun x y => c x y) a φ} :=
      ⟨fun x => a x g, fun x y => act.2 x y g⟩
    have left (g : G) : (s (t (F g))).val (e u) = g := by
      rw [h.1]
      exact act.1 g
    have right (x : H u v) : t (F ((s x).val (e u))) = x := by
      refine Eq.trans (congrArg t (Subtype.ext ?_)) (h.2.1 x)
      funext b
      exact ((s x).property b (e u)).symm.trans (congrArg (s x).val (cat.2.1 b))
    have equiv (b : H u u) (g : G) : t (F (a b g)) = c (t (F g)) b := by
      have hh : IsEndModHom (fun x y => c x y) a
          (fun x => (F g).val (rightMul H c u b x)) := by
        intro x y
        change a (c (c x y) b) g = a x (a (c y b) g)
        exact (congrArg (fun z => a z g) (cat.2.2 x y b)).trans (act.2 x (c y b) g)
      refine Eq.trans (congrArg t (Subtype.ext ?_)) (h.2.2 (F g) b hh)
      funext x
      exact (act.2 x b g).symm
    refine ⟨fun g => t (F g), fun x => (s x).val (e u), left, right, equiv, ?_⟩
    intro b x
    change (s (c x b)).val (e u) = a b ((s x).val (e u))
    have eq := equiv b ((s x).val (e u))
    rw [right] at eq
    rw [← eq, left]
  refine ⟨?_, adj, ?_, ?_, ?_⟩
  · intro O H e c u cat comm
    refine ⟨?_, ?_, ?_⟩
    · intro v
      refine ⟨fun x => cat.2.1 x, ?_⟩
      intro a b x
      exact (congrArg (fun z => c x z) (comm a b)).trans (cat.2.2 x b a).symm
    · intro v w f a x
      exact (cat.2.2 f x a).symm
    · intro M a act
      refine ⟨fun m x y => act.2 x y m, ?_⟩
      intro φ h
      have eq (b : H u u) := (h b (e u)).symm.trans (congrArg φ (cat.2.1 b))
      exact ⟨eq, fun b => (congrArg φ (cat.1 b)).trans (eq b).symm⟩
  · intro O H e c u v G K a b t s p q cat ha hb ht hp
    obtain ⟨f, g, gf, fg, hf, hg⟩ := adj H e c u v a t s cat ha ht
    obtain ⟨i, j, ji, ij, hi, hj⟩ := adj H e c u v b p q cat hb hp
    refine ⟨fun x => j (f x), fun y => g (i y), ?_, ?_, ?_, ?_⟩
    · intro x
      exact (congrArg g (ij (f x))).trans (gf x)
    · intro y
      exact (congrArg j (fg (i y))).trans (ji y)
    · intro r x
      exact (congrArg j (hf r x)).trans (hj r (f x))
    · intro r y
      exact (congrArg g (hi r y)).trans (hg r (i y))
  · intro O H e c x y f g cat gf fg hf hg
    refine ⟨g y (e y), f x (e x), ?_, ?_⟩
    · exact (hg (f x (e x)) (e y)).symm.trans
        ((congrArg (g x) (cat.2.1 _)).trans (gf x (e x)))
    · exact (hf (g y (e y)) (e x)).symm.trans
        ((congrArg (f y) (cat.2.1 _)).trans (fg y (e y)))
  · intro O H e c u cat comm
    constructor
    · intro P p hp
      refine ⟨hp.1 u, ?_⟩
      intro a b x
      exact (congrArg (fun z => p z x) (comm a b)).trans (hp.2 b a x)
    · intro v
      exact ⟨⟨fun _ h => cat.2.1 h, fun g f h => (cat.2.2 h g f).symm⟩,
        fun _ _ _ h a x => h a x⟩
