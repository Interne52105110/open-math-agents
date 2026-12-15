import OMAStatements.S_mo_326320
import Mathlib

/-!
Products are jointly monic weak products. Joint monicity descends along split span maps.
-/

open OMA.S_mo_326320 in
theorem OMA.solution : type_of% @OMA.S_mo_326320.main := by
  have crit : ∀ (C : Cat) (x y : C.Obj) (S : Span C x y),
      IsProduct S ↔ IsWeakProduct S ∧ IsJointlyMonic S := by
    intro C x y S
    constructor
    · intro p
      constructor
      · intro z f g
        obtain ⟨h,a,b,_⟩ := p z f g
        exact ⟨h,a,b⟩
      · intro z u v a b
        obtain ⟨_,_,_,e⟩ := p z (C.comp S.p1 v) (C.comp S.p2 v)
        exact (e u a b).trans (e v rfl rfl).symm
    · rintro ⟨w,m⟩ z f g
      obtain ⟨h,a,b⟩ := w z f g
      exact ⟨h,a,b,fun k c d => m z k h (c.trans a.symm) (d.trans b.symm)⟩
  have descend : ∀ {C : Cat} {x y : C.Obj} {P Q : Span C x y},
      IsJointlyMonic P → SpanLe P Q → IsJointlyMonic Q := by
    rintro C x y P Q m ⟨u,h⟩ z a b e d
    obtain ⟨f,rfl⟩ := h z a
    obtain ⟨g,rfl⟩ := h z b
    rw [C.comp_assoc, C.comp_assoc, u.comm1] at e
    rw [C.comp_assoc, C.comp_assoc, u.comm2] at d
    rw [m z f g e d]
  have top : ∀ {C : Cat} {x y : C.Obj} {P Q : Span C x y},
      IsProduct P → IsWeakProduct Q → SpanLe Q P := by
    intro C x y P Q p w
    obtain ⟨f,a,b,_⟩ := p Q.obj Q.p1 Q.p2
    refine ⟨⟨f,a,b⟩, ?_⟩
    intro z g
    obtain ⟨k,c,d⟩ := w z (C.comp P.p1 g) (C.comp P.p2 g)
    refine ⟨k, ((crit C x y P).mp p).2 z (C.comp f k) g ?_ ?_⟩
    · rw [C.comp_assoc,a,c]
    · rw [C.comp_assoc,b,d]
  refine ⟨crit, ?_, ?_, ?_, ?_, ?_⟩
  · intro C x y Q P u
    constructor
    · exact fun h => h P.obj (C.id P.obj)
    · rintro ⟨s,e⟩ z g
      exact ⟨C.comp s g, by rw [C.comp_assoc,e,C.id_comp]⟩
  · intro C x y P
    exact ⟨⟨C.id P.obj,C.comp_id _,C.comp_id _⟩,fun _ g => ⟨g,C.id_comp g⟩⟩
  · rintro C x y R Q P ⟨u,h⟩ ⟨v,k⟩
    refine ⟨⟨C.comp v.f u.f, by rw [C.comp_assoc,v.comm1,u.comm1],
      by rw [C.comp_assoc,v.comm2,u.comm2]⟩, ?_⟩
    intro z g
    obtain ⟨a,rfl⟩ := k z g
    obtain ⟨b,rfl⟩ := h z a
    exact ⟨b,(C.comp_assoc _ _ _).symm⟩
  · intro C x y P p
    have h := (crit C x y P).mp p
    have mon : ∀ Q : Span C x y, IsMaximalWeakProduct Q → IsJointlyMonic Q :=
      fun _ q => descend h.2 (q.2 P h.1 (top p q.1))
    refine ⟨fun _ => top p, ⟨h.1,fun _ w _ => top p w⟩,
      fun Q q => (crit C x y Q).mpr ⟨q.1,mon Q q⟩, ?_⟩
    intro A B a b u
    obtain ⟨f,c,d⟩ := a.1 B.obj B.p1 B.p2
    refine ⟨f,mon A a _ _ _ ?_ ?_,mon B b _ _ _ ?_ ?_⟩
    · rw [C.comp_assoc,c,u.comm1,C.comp_id]
    · rw [C.comp_assoc,d,u.comm2,C.comp_id]
    · rw [C.comp_assoc,u.comm1,c,C.comp_id]
    · rw [C.comp_assoc,u.comm2,d,C.comp_id]
  · let P := finProdSpan 2 2 (by decide)
    have w : IsWeakProduct P := by
      intro z f g
      change Fin z → Fin 2 at f g
      refine ⟨fun i => (⟨2 * (f i).val + (g i).val, by omega⟩ : Fin 4), ?_, ?_⟩
      · funext i
        apply Fin.ext
        change (2 * (f i).val + (g i).val) / 2 = (f i).val
        omega
      · funext i
        apply Fin.ext
        change (2 * (f i).val + (g i).val) % 2 = (g i).val
        omega
    have m : IsJointlyMonic P := by
      intro z f g a b
      funext i
      have e := congrArg Fin.val (congrFun a i)
      have d := congrArg Fin.val (congrFun b i)
      change Fin z → Fin 4 at f g
      change (f i).val / 2 = (g i).val / 2 at e
      change (f i).val % 2 = (g i).val % 2 at d
      exact Fin.ext (by omega)
    have p := (crit _ _ _ P).mpr ⟨w,m⟩
    have q : IsWeakProduct finDoubledSpan := by
      intro z f g
      obtain ⟨h,rfl,rfl⟩ := w z f g
      change Fin z → Fin 4 at h
      refine ⟨fun i => (⟨(h i).val, by omega⟩ : Fin 8), ?_, rfl⟩
      funext i
      apply Fin.ext
      change (h i).val % 4 / 2 = (h i).val / 2
      rw [Nat.mod_eq_of_lt (h i).isLt]
    have n : ¬ IsJointlyMonic finDoubledSpan := by
      intro h
      have e := h (1 : Nat) (fun _ => (0 : Fin 8)) (fun _ => (4 : Fin 8)) (by
        funext i
        apply Fin.ext
        change 0 % 4 / 2 = 4 % 4 / 2
        decide) (by
        funext i
        apply Fin.ext
        change 0 % 2 = 4 % 2
        decide)
      exact (by decide : (0 : Fin 8) ≠ 4) (congrFun e (0 : Fin 1))
    have no : ¬ SpanLe P finDoubledSpan := fun h => n (descend m h)
    refine ⟨p,q,n,top p q,no,fun h => no (h.2 P w (top p q)),?_,?_,
      ⟨fun _ f => ⟨f,rfl⟩,fun _ f => ⟨f,rfl⟩⟩,?_⟩
    · intro z f g _ _
      funext i
      exact Fin.elim0 (f i)
    · intro h
      obtain ⟨f,_⟩ := h (1 : Nat) (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2))
      exact Fin.elim0 (f (0 : Fin 1))
    · intro h
      obtain ⟨_,a,b⟩ := h (1 : Nat) (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
      exact (by decide : (0 : Fin 2) ≠ 1) (congrFun (a.symm.trans b) (0 : Fin 1))