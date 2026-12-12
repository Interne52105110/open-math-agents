import OMAStatements.S_mo_512002
import Mathlib

/-!
1. The presheaf colimit: a cocone `d` induces `[j, f] ↦ d_j(f)`, well defined by the cocone
   condition; uniqueness is checked on representatives.
2. A `K`-diagram in the category of elements factors through some stage `j`; the element
   `[j, id]` over `D j` is then the apex of a cocone.
3. A self-cocone `(A, x)` of the category of elements gives an idempotent `e = λ_(A,x)` with
   `X(e) x = x`; split it as `A → R → A`. Then `h ↦ X(h s) x` and `y ↦ λ_y r` are inverse,
   so `R` represents `X`, and `λ_[j,id] r` is a colimit cocone of `D`, the factorisation
   through a cocone `μ` being `s ; μ(x)`.
4. Combine 2, the smallness bound and 3.
5. In `nonSplitCat` the idempotent does not split and all legs of a cocone over the chain are
   `e`, which breaks uniqueness. In the Karoubi category idempotents split by cases, the chain
   has colimit `idemObj`, and for a filtered finite `J` a self-cocone of `J` yields an
   idempotent of `D`, whose splitting is a colimit.
-/

open OMA.S_mo_512002 in
theorem OMA.solution : type_of% @OMA.S_mo_512002.main := by
  have pext : ∀ {C : SmallCat} {X Y : Presheaf C} (f g : PShHom X Y),
      (∀ A x, f.app A x = g.app A x) → f = g := by
    intro C X Y f g h
    cases f
    cases g
    congr
    funext A x
    exact h A x
  have P2 : ∀ {K : SmallCat → Type} {C : SmallCat},
      Nonempty (YonedaColimPreservesFiltered K C) →
      ∀ {J : SmallCat}, Nonempty (IsFilteredBy K J) → ∀ (D : Functor J C),
        Nonempty (IsFilteredBy K (ElemCat (yonedaColim D))) := by
    intro K C hP J hJ D
    obtain ⟨P⟩ := hP
    obtain ⟨F⟩ := hJ
    refine ⟨fun {I} hI D' => ?_⟩
    obtain ⟨j, legs, hlegs, hcomm⟩ := P F D hI D'
    refine ⟨⟨D.obj j, Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id (D.obj j)⟩⟩,
      { leg := fun i => ⟨legs i, ?_⟩, comm := fun u => Subtype.ext (hcomm u) }⟩
    show Quotient.mk (yonedaColimSetoid D (D'.obj i).1) ⟨j, C.comp (legs i) (C.id (D.obj j))⟩ =
      (D'.obj i).2
    rw [C.comp_id]
    exact hlegs i
  have P3 : ∀ {J C : SmallCat} (D : Functor J C), Nonempty (HasSplitIdempotents C) →
      Nonempty (HasSelfCocone (ElemCat (yonedaColim D))) →
      Nonempty (IsRepresentable (yonedaColim D)) ∧ Nonempty (ColimitCocone D) := by
    intro J C D hS hC
    obtain ⟨S⟩ := hS
    obtain ⟨⟨⟨A, x⟩, L⟩⟩ := hC
    let lg : ∀ p : (ElemCat (yonedaColim D)).Obj, C.Hom p.1 A := fun p => (L.leg p).1
    have lgx : ∀ (B : C.Obj) (y : (yonedaColim D).obj B), (yonedaColim D).map (lg ⟨B, y⟩) x = y :=
      fun B y => (L.leg ⟨B, y⟩).2
    have lcomm : ∀ (B : C.Obj) (y : (yonedaColim D).obj B) (q : (ElemCat (yonedaColim D)).Obj)
        (h : C.Hom B q.1), (yonedaColim D).map h q.2 = y → C.comp h (lg q) = lg ⟨B, y⟩ :=
      fun B y q h hh => congrArg Subtype.val (L.comm (j := ⟨B, y⟩) (k := q) ⟨h, hh⟩)
    have hidem : C.comp (lg ⟨A, x⟩) (lg ⟨A, x⟩) = lg ⟨A, x⟩ :=
      lcomm A x ⟨A, x⟩ (lg ⟨A, x⟩) (lgx A x)
    obtain ⟨R, r, s, hsr, hrs⟩ := S (lg ⟨A, x⟩) hidem
    let Φ : ∀ {B : C.Obj}, Cocone D B → ∀ {A' : C.Obj}, (yonedaColim D).obj A' → C.Hom A' B :=
      fun {B} d {A'} => Quotient.lift (fun p => C.comp p.2 (d.leg p.1)) (fun p q h => by
        have h' : YonedaColimRel D A' p q := h
        clear h
        induction h' with
        | step u f =>
          show C.comp f (d.leg _) = C.comp (C.comp f (D.map u)) (d.leg _)
          rw [C.comp_assoc, d.comm u]
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2)
    have Φnat : ∀ {B : C.Obj} (d : Cocone D B) {A' A'' : C.Obj} (h : C.Hom A' A'')
        (y : (yonedaColim D).obj A''), Φ d ((yonedaColim D).map h y) = C.comp h (Φ d y) := by
      intro B d A' A'' h y
      obtain ⟨p, rfl⟩ := Quotient.exists_rep y
      exact C.comp_assoc _ _ _
    have hq : ∀ {j k : J.Obj} (u : J.Hom j k),
        (yonedaColim D).map (D.map u) (Quotient.mk (yonedaColimSetoid D (D.obj k))
          ⟨k, C.id (D.obj k)⟩) = Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id (D.obj j)⟩ := by
      intro j k u
      show Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨k, C.comp (D.map u) (C.id (D.obj k))⟩ = _
      rw [C.comp_id]
      apply Quotient.sound
      have h := YonedaColimRel.step (D := D) (A := D.obj j) u (C.id (D.obj j))
      rw [C.id_comp] at h
      exact YonedaColimRel.symm h
    let pt : J.Obj → (ElemCat (yonedaColim D)).Obj := fun j =>
      ⟨D.obj j, Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id (D.obj j)⟩⟩
    let cc : Cocone D R :=
      { leg := fun j => C.comp (lg (pt j)) r
        comm := fun {j k} u => by
          show C.comp (D.map u) (C.comp (lg (pt k)) r) = C.comp (lg (pt j)) r
          rw [← C.comp_assoc, lcomm (D.obj j) _ (pt k) (D.map u) (hq u)] }
    refine ⟨⟨⟨R, ?_⟩⟩, ⟨⟨R, cc, ?_⟩⟩⟩
    · let H : PShHom (yo C R) (yonedaColim D) :=
        { app := fun B h => (yonedaColim D).map (C.comp h s) x
          naturality := fun {B B'} f h => by
            exact (congrArg (fun t => (yonedaColim D).map t x) (C.comp_assoc f h s)).trans
              ((yonedaColim D).map_comp f (C.comp h s) x) }
      let Iv : PShHom (yonedaColim D) (yo C R) :=
        { app := fun B y => C.comp (lg ⟨B, y⟩) r
          naturality := fun {B B'} f y => by
            exact (congrArg (fun t => C.comp t r)
              (lcomm B ((yonedaColim D).map f y) ⟨B', y⟩ f rfl)).symm.trans
              (C.comp_assoc _ _ _) }
      refine ⟨H, Iv, ?_, ?_⟩
      · apply pext
        intro B (h : C.Hom B R)
        show C.comp (lg ⟨B, (yonedaColim D).map (C.comp h s) x⟩) r = h
        rw [← lcomm B _ ⟨A, x⟩ (C.comp h s) rfl, ← hrs]
        simp only [C.comp_assoc]
        rw [← C.comp_assoc s r, hsr, C.id_comp, C.comp_id]
      · apply pext
        intro B y
        show (yonedaColim D).map (C.comp (C.comp (lg ⟨B, y⟩) r) s) x = y
        rw [C.comp_assoc, hrs, lcomm B y ⟨A, x⟩ (lg ⟨B, y⟩) (lgx B y), lgx]
    · refine ⟨fun d => C.comp s (Φ d x), fun d j => ?_, fun d f hf => ?_⟩
      · show C.comp (C.comp (lg (pt j)) r) (C.comp s (Φ d x)) = d.leg j
        have e1 : C.comp (lg ⟨A, x⟩) (Φ d x) = Φ d x :=
          (Φnat d (lg ⟨A, x⟩) x).symm.trans (congrArg (Φ d) (lgx A x))
        have e2 : C.comp (lg (pt j)) (Φ d x) = d.leg j :=
          (Φnat d (lg (pt j)) x).symm.trans
            ((congrArg (Φ d) (lgx (D.obj j) (pt j).2)).trans (C.id_comp _))
        rw [C.comp_assoc, ← C.comp_assoc r, hrs, e1, e2]
      · obtain ⟨⟨j0, g⟩, hx⟩ := Quotient.exists_rep x
        have hg : (yonedaColim D).map g (pt j0).2 = x := by
          show Quotient.mk (yonedaColimSetoid D A) ⟨j0, C.comp g (C.id (D.obj j0))⟩ = x
          rw [C.comp_id]
          exact hx
        have h1 := lcomm A x (pt j0) g hg
        have h2 : Φ d x = C.comp g (d.leg j0) := by
          rw [← hx]
          rfl
        have hf' : C.comp (C.comp (lg (pt j0)) r) f = d.leg j0 := hf j0
        calc f = C.comp (C.comp s r) (C.comp (C.comp s r) f) := by
              rw [hsr, C.id_comp, C.id_comp]
          _ = C.comp s (C.comp (C.comp (C.comp r s) r) f) := by simp only [C.comp_assoc]
          _ = C.comp s (C.comp (C.comp (C.comp g (lg (pt j0))) r) f) := by
              rw [hrs, h1]
          _ = C.comp s (C.comp g (d.leg j0)) := by
              rw [← hf']
              simp only [C.comp_assoc]
          _ = C.comp s (Φ d x) := by rw [h2]
  have G : ∀ {C : SmallCat}, HasSplitIdempotents C → ∀ {J : SmallCat}, HasSelfCocone J →
      ∀ (D : Functor J C), ColimitCocone D := by
    intro C S J hJ D
    obtain ⟨j0, lam⟩ := hJ
    have lc : ∀ {j k : J.Obj} (u : J.Hom j k), J.comp u (lam.leg k) = lam.leg j :=
      fun u => lam.comm u
    have hidem : C.comp (D.map (lam.leg j0)) (D.map (lam.leg j0)) = D.map (lam.leg j0) := by
      exact (D.map_comp _ _).symm.trans (congrArg D.map (lc _))
    obtain ⟨R, r, s, hsr, hrs⟩ := S (A := D.obj j0) (D.map (lam.leg j0)) hidem
    let cc : Cocone D R :=
      { leg := fun j => C.comp (D.map (lam.leg j)) r
        comm := fun {j k} u => by
          show C.comp (D.map u) (C.comp (D.map (lam.leg k)) r) = C.comp (D.map (lam.leg j)) r
          exact (C.comp_assoc _ _ _).symm.trans (congrArg (fun t => C.comp t r)
            ((D.map_comp _ _).symm.trans (congrArg D.map (lc u)))) }
    refine ⟨R, cc, ⟨fun d => C.comp s (d.leg j0), fun d j => ?_, fun d f hf => ?_⟩⟩
    · show C.comp (C.comp (D.map (lam.leg j)) r) (C.comp s (d.leg j0)) = d.leg j
      rw [C.comp_assoc, ← C.comp_assoc r, hrs]
      exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun t => C.comp t (d.leg j0))
              ((D.map_comp _ _).symm.trans (congrArg D.map (lc _)))).trans (d.comm _))
    · have hf' : C.comp (C.comp (D.map (lam.leg j0)) r) f = d.leg j0 := hf j0
      calc f = C.comp (C.comp s r) (C.comp (C.comp s r) f) := by
            rw [hsr, C.id_comp, C.id_comp]
        _ = C.comp s (C.comp (C.comp (C.comp r s) r) f) := by simp only [C.comp_assoc]
        _ = C.comp s (d.leg j0) := by
            rw [hrs]
            exact congrArg (C.comp s) hf'
  have beqF : ∀ j : ℕ, Nat.beq j (j + 1) = false := by
    intro j
    cases h : Nat.beq j (j + 1) with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
  have chainLeg : ∀ (j : ℕ) (z : Mon2),
      mon2Mul (if Nat.beq j (j + 1) then Mon2.one else Mon2.idem) z = Mon2.idem := by
    intro j z
    rw [beqF j]
    cases z <;> rfl
  have splitSplit : HasSplitIdempotents splitIdemCat := by
    intro A e _
    cases A with
    | unitObj =>
      cases e with
      | one => exact ⟨SplitObj.unitObj, (Mon2.one : Mon2), (Mon2.one : Mon2), rfl, rfl⟩
      | idem => exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
    | idemObj => exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
  refine ⟨fun {J C} D => ?_, P2, P3, ?_, ?_, ?_, ⟨splitSplit⟩, ?_, ?_⟩
  · let fac : ∀ {Y : Presheaf C}, PShCocone D Y → PShHom (yonedaColim D) Y := fun {Y} d =>
      { app := fun A => Quotient.lift (fun p => (d.leg p.1).app A p.2) (fun p q h => by
          have h' : YonedaColimRel D A p q := h
          clear h
          induction h' with
          | step u f =>
            exact (congrArg (fun φ => PShHom.app φ A f) (d.comm u)).symm
          | symm _ ih => exact ih.symm
          | trans _ _ ih1 ih2 => exact ih1.trans ih2)
        naturality := fun {A B} h y => by
          obtain ⟨p, rfl⟩ := Quotient.exists_rep y
          exact (d.leg p.1).naturality h p.2 }
    refine ⟨⟨fun d => fac d, fun d j => pext _ _ (fun A f => rfl), fun d f hf => ?_⟩⟩
    refine pext _ _ (fun A y => ?_)
    obtain ⟨p, rfl⟩ := Quotient.exists_rep y
    exact congrArg (fun φ => PShHom.app φ A p.2) (hf p.1)
  · intro K C hS hP hB hA
    obtain ⟨B⟩ := hB
    obtain ⟨pres⟩ := hA
    exact ⟨⟨fun {J} hJ D =>
        Classical.choice (P3 D hS (Nonempty.map (B hJ D) (P2 hP ⟨hJ⟩ D))).2, pres⟩⟩
  · intro S
    obtain ⟨t, b, a, h1, h2⟩ := S (A := ()) Mon2.idem rfl
    change mon2Mul a b = Mon2.one at h1
    change mon2Mul b a = Mon2.idem at h2
    revert h1 h2
    cases a <;> cases b <;> decide
  · intro col
    obtain ⟨R, c, hc⟩ := col
    have hl : ∀ j, c.leg j = Mon2.idem := fun j =>
      (c.comm (j := j) (k := Nat.succ j) ⟨Nat.le_succ j⟩).symm.trans (chainLeg j _)
    have u1 := hc.uniq c Mon2.one (fun j => by rw [hl j]; rfl)
    have u2 := hc.uniq c Mon2.idem (fun j => by rw [hl j]; rfl)
    have e : (Mon2.one : Mon2) = Mon2.idem := u1.trans u2.symm
    exact Mon2.noConfusion e
  · refine ⟨⟨SplitObj.idemObj, { leg := fun _ => (), comm := fun _ => rfl }, ?_⟩⟩
    refine ⟨fun {B} _ => ?_, fun {B} d j => ?_, fun {B} d f _ => ?_⟩
    · cases B <;> exact ()
    · cases B with
      | unitObj =>
        exact ((d.comm (j := j) (k := Nat.succ j) ⟨Nat.le_succ j⟩).symm.trans (chainLeg j _)).symm
      | idemObj => rfl
    · cases B <;> rfl
  · intro J hF hFil D
    obtain ⟨F⟩ := hF
    obtain ⟨Fl⟩ := hFil
    exact ⟨G splitSplit (Fl F (idFunctor J)) D⟩
