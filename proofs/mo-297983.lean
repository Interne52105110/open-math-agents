import OMAStatements.S_mo_297983
import Mathlib

/-!
Evaluation of cochains on formal chains is additive, commutes with integer rescaling and with
linear extension (`chainBind`); these facts are proved by building, for each `AbGroupData`, an
`AddCommGroup` instance whose `zsmul` is `intSmul`. Parts 1 and 2 are then the usual cochain
computations, part 3 is a telescoping induction along the attaching word, and part 4 is a
finite computation on the torus with `V_4` and `Z/2`.
-/

open OMA.S_mo_297983 in
theorem OMA.solution : type_of% @OMA.S_mo_297983.main := by
  have hsm : ∀ (A : AbGroupData),
      (∀ (m n : Int) (a : A.carrier), intSmul A (m * n) a = intSmul A m (intSmul A n a)) ∧
      (∀ (m : Int) (a b : A.carrier),
        intSmul A m (A.add a b) = A.add (intSmul A m a) (intSmul A m b)) ∧
      (∀ (m : Int), intSmul A m A.zero = A.zero) ∧
      (∀ (a : A.carrier), intSmul A (-1) a = A.neg a) ∧
      (∀ (a : A.carrier), intSmul A 1 a = a) := by
    intro A
    let _ : AddCommGroup A.carrier :=
      { add := A.add
        zero := A.zero
        neg := A.neg
        add_assoc := A.add_assoc
        zero_add := A.zero_add
        add_zero := A.add_zero
        nsmul := fun n a => natSmul A n a
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun n a => A.add_comm a (natSmul A n a)
        zsmul := fun m a => intSmul A m a
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun n a => A.add_comm a (natSmul A n a)
        zsmul_neg' := fun _ _ => rfl
        neg_add_cancel := A.add_left_neg
        add_comm := A.add_comm }
    refine ⟨fun m n a => ?_, fun m a b => ?_, fun m => ?_, fun a => ?_, fun a => ?_⟩
    · show (m * n) • a = m • n • a
      rw [mul_zsmul]
    · show m • (a + b) = m • a + m • b
      rw [zsmul_add]
    · show m • (0 : A.carrier) = 0
      rw [zsmul_zero]
    · show (-1 : ℤ) • a = -a
      rw [neg_one_zsmul]
    · show (1 : ℤ) • a = a
      rw [one_zsmul]
  have Lev : ∀ (A : AbGroupData) {X : Type} (α : X → A.carrier) (c1 c2 : Chain X),
      evalChain A α (chainAdd c1 c2) = A.add (evalChain A α c1) (evalChain A α c2) := by
    intro A X α c1 c2
    induction c1 with
    | nil => exact (A.zero_add _).symm
    | cons p rest ih =>
      obtain ⟨m, x⟩ := p
      show A.add (intSmul A m (α x)) (evalChain A α (chainAdd rest c2)) =
        A.add (A.add (intSmul A m (α x)) (evalChain A α rest)) (evalChain A α c2)
      rw [ih, A.add_assoc]
  have Lmap : ∀ (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : Int) (c : Chain X),
      evalChain A α (c.map (fun p => (m * p.1, p.2))) = intSmul A m (evalChain A α c) := by
    intro A X α m c
    obtain ⟨h1, h2, h3, _, _⟩ := hsm A
    induction c with
    | nil => exact (h3 m).symm
    | cons p rest ih =>
      obtain ⟨n, x⟩ := p
      show A.add (intSmul A (m * n) (α x))
          (evalChain A α (List.map (fun p : Int × X => (m * p.1, p.2)) rest)) =
        intSmul A m (A.add (intSmul A n (α x)) (evalChain A α rest))
      rw [ih, h2, h1]
  have Lbind : ∀ (A : AbGroupData) {X Y : Type} (α : Y → A.carrier) (f : X → Chain Y)
      (c : Chain X),
      evalChain A α (chainBind f c) = evalChain A (fun x => evalChain A α (f x)) c := by
    intro A X Y α f c
    induction c with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨m, x⟩ := p
      show evalChain A α (chainAdd (List.map (fun p : Int × Y => (m * p.1, p.2)) (f x))
          (chainBind f rest)) =
        A.add (intSmul A m (evalChain A α (f x))) (evalChain A (fun x => evalChain A α (f x)) rest)
      rw [Lev, Lmap, ih]
  have Lzero : ∀ (A : AbGroupData) {X : Type} (α : X → A.carrier) (c : Chain X),
      (∀ x, α x = A.zero) → evalChain A α c = A.zero := by
    intro A X α c hα
    obtain ⟨_, _, h3, _, _⟩ := hsm A
    induction c with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨m, x⟩ := p
      show A.add (intSmul A m (α x)) (evalChain A α rest) = A.zero
      rw [hα x, h3, ih, A.zero_add]
  have Lneg : ∀ (A : AbGroupData) {X : Type} (α : X → A.carrier) (c : Chain X),
      evalChain A α (chainNeg c) = A.neg (evalChain A α c) := by
    intro A X α c
    obtain ⟨_, _, _, h4, _⟩ := hsm A
    have e : chainNeg c = c.map (fun p => ((-1 : Int) * p.1, p.2)) := by
      simp only [chainNeg, neg_one_mul]
    rw [e, Lmap, h4]
  have P3 : ∀ (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)),
      wordHolonomy G φ w = G.one → ∀ (A : AbGroupData) (α : BarTuple G 1 → A.carrier),
      evalChain A α (chainBind (barBoundary G 1) (fill2 G φ w)) =
        evalChain A α (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) := by
    intro G H₁ φ w hw A α
    let _ : AddCommGroup A.carrier :=
      { add := A.add
        zero := A.zero
        neg := A.neg
        add_assoc := A.add_assoc
        zero_add := A.zero_add
        add_zero := A.add_zero
        nsmul := fun n a => natSmul A n a
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun n a => A.add_comm a (natSmul A n a)
        zsmul := fun m a => intSmul A m a
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun n a => A.add_comm a (natSmul A n a)
        zsmul_neg' := fun _ _ => rfl
        neg_add_cancel := A.add_left_neg
        add_comm := A.add_comm }
    have hb : ∀ a g : G.carrier, evalChain A α (barBoundary G 1 (pair2 a g)) =
        α (single1 a) - α (single1 (G.mul a g)) + α (single1 g) := by
      intro a g
      have f2 : barFace G ⟨2, by omega⟩ (pair2 a g) = single1 a := by
        funext j
        rw [Subsingleton.elim j 0]
        rfl
      have f1 : barFace G ⟨1, by omega⟩ (pair2 a g) = single1 (G.mul a g) := by
        funext j
        rw [Subsingleton.elim j 0]
        rfl
      have f0 : barFace G ⟨0, by omega⟩ (pair2 a g) = single1 g := by
        funext j
        rw [Subsingleton.elim j 0]
        rfl
      show altSign 2 • α (barFace G ⟨2, by omega⟩ (pair2 a g)) +
          (altSign 1 • α (barFace G ⟨1, by omega⟩ (pair2 a g)) +
            (altSign 0 • α (barFace G ⟨0, by omega⟩ (pair2 a g)) + 0)) = _
      rw [f2, f1, f0, show altSign 2 = 1 by decide, show altSign 1 = -1 by decide,
        show altSign 0 = 1 by decide, one_zsmul, one_zsmul, neg_one_zsmul]
      abel
    have claim : ∀ (v : List (Bool × H₁)) (acc : G.carrier),
        evalChain A (fun t => evalChain A α (barBoundary G 1 t)) (fill2Aux G φ acc v) =
          α (single1 acc) - α (single1 (G.mul acc (wordHolonomy G φ v))) +
            evalChain A (fun e => α (single1 (φ e))) (wordToChain v) := by
      intro v
      induction v with
      | nil =>
        intro acc
        show (0 : A.carrier) = α (single1 acc) - α (single1 (G.mul acc G.one)) + 0
        rw [G.mul_one, sub_self, add_zero]
      | cons p rest ih =>
        intro acc
        obtain ⟨b, e⟩ := p
        cases b with
        | true =>
          show (1 : ℤ) • evalChain A α (barBoundary G 1 (pair2 acc (φ e))) +
              evalChain A (fun t => evalChain A α (barBoundary G 1 t))
                (fill2Aux G φ (G.mul acc (φ e)) rest) =
            α (single1 acc) - α (single1 (G.mul acc (G.mul (φ e) (wordHolonomy G φ rest)))) +
              ((1 : ℤ) • α (single1 (φ e)) +
                evalChain A (fun e => α (single1 (φ e))) (wordToChain rest))
          rw [hb, ih, G.mul_assoc, one_zsmul, one_zsmul]
          abel
        | false =>
          show (-1 : ℤ) • evalChain A α (barBoundary G 1 (pair2 (G.mul acc (G.inv (φ e))) (φ e))) +
              evalChain A (fun t => evalChain A α (barBoundary G 1 t))
                (fill2Aux G φ (G.mul acc (G.inv (φ e))) rest) =
            α (single1 acc) -
                α (single1 (G.mul acc (G.mul (G.inv (φ e)) (wordHolonomy G φ rest)))) +
              ((-1 : ℤ) • α (single1 (φ e)) +
                evalChain A (fun e => α (single1 (φ e))) (wordToChain rest))
          rw [hb, ih, G.mul_assoc, G.mul_assoc, G.mul_left_inv, G.mul_one, neg_one_zsmul,
            neg_one_zsmul]
          abel
    have hsingle : ∀ x : BarTuple G 1, evalChain A α [(1, x)] = α x := by
      intro x
      show (1 : ℤ) • α x + 0 = α x
      rw [one_zsmul, add_zero]
    rw [Lbind, Lbind]
    simp only [hsingle]
    show evalChain A (fun t => evalChain A α (barBoundary G 1 t)) (fill2Aux G φ G.one w) = _
    rw [claim w G.one, hw, G.mul_one, sub_self, zero_add]
  have hbd0 : ∀ (A : AbGroupData) (α : BarTuple v4Group 0 → A.carrier)
      (t : BarTuple v4Group 1), evalChain A α (barBoundary v4Group 0 t) = A.zero := by
    intro A α t
    obtain ⟨_, _, _, h4, h5⟩ := hsm A
    have e : barFace v4Group ⟨1, by omega⟩ t = barFace v4Group ⟨0, by omega⟩ t :=
      funext (fun j => j.elim0)
    show A.add (intSmul A (altSign 1) (α (barFace v4Group ⟨1, by omega⟩ t)))
        (A.add (intSmul A (altSign 0) (α (barFace v4Group ⟨0, by omega⟩ t))) A.zero) = A.zero
    rw [e, show altSign 1 = -1 by decide, show altSign 0 = 1 by decide, h4, h5, A.add_zero,
      A.add_left_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M G A f k
    refine ⟨?_, ?_⟩
    · intro ω hω c
      show evalChain A (fun c' => evalChain A ω (f.map k c')) (M.bdry k c) = A.zero
      rw [← Lbind A ω (f.map k) (M.bdry k c), ← f.comm k c A ω, Lbind]
      exact Lzero A (fun x => evalChain A ω (barBoundary G k x)) (f.map (k + 1) c)
        (fun t => hω t)
    · rintro ω ⟨η, hη⟩
      refine ⟨fun c' => evalChain A η (f.map k c'), fun c => ?_⟩
      show evalChain A ω (f.map (k + 1) c) =
        evalChain A (fun c' => evalChain A η (f.map k c')) (M.bdry k c)
      rw [show ω = (fun t => evalChain A η (barBoundary G k t)) from funext hη,
        ← Lbind A η (barBoundary G k) (f.map (k + 1) c), f.comm k c A η, Lbind]
  · intro M G A f f' s k ω hω
    refine ⟨fun c' => evalChain A ω (s.hom k c'), fun c => ?_⟩
    have h := s.cond_succ k c A ω
    unfold chainSub at h
    rw [Lev, Lev, Lneg, Lbind, Lbind,
      Lzero A (fun x => evalChain A ω (barBoundary G (k + 1) x)) (s.hom (k + 1) c)
        (fun t => hω t), A.zero_add] at h
    exact h
  · intro G H₁ φ w hw
    refine ⟨P3 G H₁ φ w hw, fun A η => ?_⟩
    obtain ⟨_, _, _, _, h5⟩ := hsm A
    have h := P3 G H₁ φ w hw A η
    have hs1 : ∀ x : BarTuple G 1, evalChain A η [(1, x)] = η x := by
      intro x
      show A.add (intSmul A 1 (η x)) A.zero = η x
      rw [h5, A.add_zero]
    rw [Lbind, Lbind] at h
    simp only [hs1] at h
    exact h
  · have hhol : wordHolonomy v4Group torusPhi torusWord = v4Group.one := rfl
    refine ⟨hhol, ?_, ?_⟩
    · have key : ∀ a1 a2 b1 b2 c1 c2 : Bool,
          @Eq Bool (barCoboundary v4Group z2AbGroup 2 v4CupCocycle
            (fun i : Fin 3 => if i.val = 0 then (a1, a2) else if i.val = 1 then (b1, b2)
              else (c1, c2))) false := by
        intro a1 a2 b1 b2 c1 c2
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      intro t
      have ht : t = fun i : Fin 3 => if i.val = 0 then (Prod.fst (t 0), Prod.snd (t 0))
          else if i.val = 1 then (Prod.fst (t 1), Prod.snd (t 1))
          else (Prod.fst (t 2), Prod.snd (t 2)) := by
        funext i
        fin_cases i <;> rfl
      rw [ht]
      exact key _ _ _ _ _ _
    · refine ⟨⟨fun k => match k with
          | 0 => fun _ => []
          | 1 => fun e => [(1, single1 (torusPhi e))]
          | 2 => fun _ => fill2 v4Group torusPhi torusWord
          | _ + 3 => fun c => Empty.elim c, ?_⟩, fun _ => rfl, rfl, ?_⟩
      · intro k c
        match k, c with
        | 0, c =>
          intro A α
          obtain ⟨_, _, h3, _, _⟩ := hsm A
          show evalChain A α (chainBind (barBoundary v4Group 0) [(1, single1 (torusPhi c))]) =
            evalChain A α []
          rw [Lbind]
          show A.add (intSmul A 1 (evalChain A α (barBoundary v4Group 0 (single1 (torusPhi c)))))
              A.zero = A.zero
          rw [hbd0, h3, A.add_zero]
        | 1, _ => exact P3 v4Group Bool torusPhi torusWord hhol
        | _ + 2, c => exact Empty.elim c
      · rintro ⟨β, hβ⟩
        have h1 : true = morseCoboundary torusHandleComplex z2AbGroup 1 β () := hβ ()
        have key : ∀ x y : Bool,
            @Eq Bool (evalChain z2AbGroup (fun b : Bool => if b then y else x)
              (wordToChain torusWord)) false := by
          intro x y
          cases x <;> cases y <;> rfl
        have hβ' : β = fun b : Bool => if b then β true else β false := by
          funext b
          cases b <;> rfl
        have h2 : morseCoboundary torusHandleComplex z2AbGroup 1 β () = false := by
          rw [hβ']
          exact key (β false) (β true)
        rw [h2] at h1
        cases h1
