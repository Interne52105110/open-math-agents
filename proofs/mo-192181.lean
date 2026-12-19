import OMAStatements.S_mo_192181
import Mathlib

/-!
Hilbert-style reasoning is done through contexts: a derivation from hypotheses `Γ` of `φ` is a
proof of `List.foldr imp φ Γ`; modus ponens and lifting of theorems work in any context, and
assumptions are read off with the `K` axiom. From this we get the conjunction rules, Löb's rule
(with the diagonal fixed point and `HBL1`-`HBL3`), G2, the guarded predicate facts, and, for the
logic `GL` (seen as a `ProvTheory`), the derivation of `□φ → □□φ` from Löb's axiom applied to
`φ ∧ □φ` and the fixed-point equivalence. Kripke soundness is by induction on proofs (Löb's
axiom by well-founded induction). The four sharpness models are Boolean-valued.
-/

open OMA.S_mo_192181 in
theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  -- propositional toolkit
  have IS : ∀ (T : ProvTheory) (a : T.Form), T.Thm (T.imp a a) := fun T a =>
    T.mp _ _ (T.mp _ _ (T.axS a (T.imp a a) a) (T.axK a (T.imp a a))) (T.axK a a)
  have WK : ∀ (T : ProvTheory) (a b : T.Form), T.Thm b → T.Thm (T.imp a b) :=
    fun T a b h => T.mp _ _ (T.axK b a) h
  have SR : ∀ (T : ProvTheory) (a b c : T.Form), T.Thm (T.imp a (T.imp b c)) →
      T.Thm (T.imp a b) → T.Thm (T.imp a c) :=
    fun T a b c h1 h2 => T.mp _ _ (T.mp _ _ (T.axS a b c) h1) h2
  have SY : ∀ (T : ProvTheory) (a b c : T.Form), T.Thm (T.imp a b) →
      T.Thm (T.imp b c) → T.Thm (T.imp a c) :=
    fun T a b c h1 h2 => SR T a b c (WK T a _ h2) h1
  have KC : ∀ (T : ProvTheory) (Γ : List T.Form) (x y : T.Form),
      T.Thm (T.imp (List.foldr T.imp (T.imp x y) Γ)
        (T.imp (List.foldr T.imp x Γ) (List.foldr T.imp y Γ))) := by
    intro T Γ x y
    induction Γ with
    | nil => exact IS T _
    | cons a Γ ih =>
      show T.Thm (T.imp (T.imp a (List.foldr T.imp (T.imp x y) Γ))
        (T.imp (T.imp a (List.foldr T.imp x Γ)) (T.imp a (List.foldr T.imp y Γ))))
      exact SY T _ _ _ (T.mp _ _ (T.axS a _ _) (WK T a _ ih)) (T.axS a _ _)
  have MPC : ∀ (T : ProvTheory) (Γ : List T.Form) (x y : T.Form),
      T.Thm (List.foldr T.imp (T.imp x y) Γ) → T.Thm (List.foldr T.imp x Γ) →
      T.Thm (List.foldr T.imp y Γ) :=
    fun T Γ x y h1 h2 => T.mp _ _ (T.mp _ _ (KC T Γ x y) h1) h2
  have LIFT : ∀ (T : ProvTheory) (Γ : List T.Form) (x : T.Form), T.Thm x →
      T.Thm (List.foldr T.imp x Γ) := by
    intro T Γ x h
    induction Γ with
    | nil => exact h
    | cons a Γ ih => exact WK T a _ ih
  have W : ∀ (T : ProvTheory) (Γ : List T.Form) (a : T.Form),
      T.Thm (T.imp a (List.foldr T.imp a Γ)) := by
    intro T Γ a
    induction Γ with
    | nil => exact IS T a
    | cons g Γ ih => exact SY T _ _ _ ih (T.axK _ g)
  have AS : ∀ (T : ProvTheory) (Γ1 Γ2 : List T.Form) (a : T.Form),
      T.Thm (List.foldr T.imp a (Γ1 ++ a :: Γ2)) := by
    intro T Γ1 Γ2 a
    induction Γ1 with
    | nil => exact W T Γ2 a
    | cons b Γ1 ih => exact WK T b _ ih
  have DNI : ∀ (T : ProvTheory) (b : T.Form), T.Thm (T.imp b (T.imp (T.imp b T.bot) T.bot)) :=
    fun T b => MPC T [b, T.imp b T.bot] b T.bot (AS T [b] [] (T.imp b T.bot))
      (AS T [] [T.imp b T.bot] b)
  have CE1i : ∀ (T : ProvTheory) (x y : T.Form), T.Thm (T.imp (tAnd T x y) x) := by
    intro T x y
    have s1 : T.Thm (List.foldr T.imp T.bot [tAnd T x y, T.imp x T.bot, x]) :=
      MPC T _ x T.bot (AS T [tAnd T x y] [x] (T.imp x T.bot))
        (AS T [tAnd T x y, T.imp x T.bot] [] x)
    have s2 : T.Thm (List.foldr T.imp (T.imp y T.bot) [tAnd T x y, T.imp x T.bot, x]) :=
      MPC T _ T.bot _ (LIFT T _ _ (T.axK T.bot y)) s1
    have s3 : T.Thm (List.foldr T.imp T.bot [tAnd T x y, T.imp x T.bot]) :=
      MPC T _ (T.imp x (T.imp y T.bot)) T.bot (AS T [] [T.imp x T.bot] (tAnd T x y)) s2
    exact MPC T [tAnd T x y] (T.imp (T.imp x T.bot) T.bot) x (LIFT T _ _ (T.axDN x)) s3
  have CE2i : ∀ (T : ProvTheory) (x y : T.Form), T.Thm (T.imp (tAnd T x y) y) := by
    intro T x y
    have s1 : T.Thm (List.foldr T.imp (T.imp x (T.imp y T.bot)) [tAnd T x y, T.imp y T.bot]) :=
      MPC T _ (T.imp y T.bot) _ (LIFT T _ _ (T.axK (T.imp y T.bot) x))
        (AS T [tAnd T x y] [] (T.imp y T.bot))
    have s2 : T.Thm (List.foldr T.imp T.bot [tAnd T x y, T.imp y T.bot]) :=
      MPC T _ (T.imp x (T.imp y T.bot)) T.bot (AS T [] [T.imp y T.bot] (tAnd T x y)) s1
    exact MPC T [tAnd T x y] (T.imp (T.imp y T.bot) T.bot) y (LIFT T _ _ (T.axDN y)) s2
  have CIi : ∀ (T : ProvTheory) (x y : T.Form), T.Thm (T.imp x (T.imp y (tAnd T x y))) := by
    intro T x y
    have s1 : T.Thm (List.foldr T.imp (T.imp y T.bot) [x, y, T.imp x (T.imp y T.bot)]) :=
      MPC T _ x _ (AS T [x, y] [] (T.imp x (T.imp y T.bot)))
        (AS T [] [y, T.imp x (T.imp y T.bot)] x)
    exact MPC T [x, y, T.imp x (T.imp y T.bot)] y T.bot s1
      (AS T [x] [T.imp x (T.imp y T.bot)] y)
  have CE1 : ∀ (T : ProvTheory) (x y : T.Form), T.Thm (tAnd T x y) → T.Thm x :=
    fun T x y h => T.mp _ _ (CE1i T x y) h
  have CE2 : ∀ (T : ProvTheory) (x y : T.Form), T.Thm (tAnd T x y) → T.Thm y :=
    fun T x y h => T.mp _ _ (CE2i T x y) h
  have CI : ∀ (T : ProvTheory) (x y : T.Form), T.Thm x → T.Thm y → T.Thm (tAnd T x y) :=
    fun T x y hx hy => T.mp _ _ (T.mp _ _ (CIi T x y) hx) hy
  -- (1) Löb and G2
  have hlob : ∀ T : ProvTheory, HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
      ∀ ψ : T.Form, T.Thm (T.imp (T.Box ψ) ψ) → T.Thm ψ := by
    intro T h1 h2 h3 hd ψ h
    obtain ⟨δ, hδ⟩ := hd ψ
    have d1 : T.Thm (T.imp δ (T.imp (T.Box δ) ψ)) :=
      CE1 T (T.imp δ (T.imp (T.Box δ) ψ)) (T.imp (T.imp (T.Box δ) ψ) δ) hδ
    have d2 : T.Thm (T.imp (T.imp (T.Box δ) ψ) δ) :=
      CE2 T (T.imp δ (T.imp (T.Box δ) ψ)) (T.imp (T.imp (T.Box δ) ψ) δ) hδ
    have n2 : T.Thm (T.imp (T.Box δ) (T.Box (T.imp (T.Box δ) ψ))) :=
      T.mp _ _ (h2 _ _) (h1 _ d1)
    have n4 : T.Thm (T.imp (T.Box δ) (T.imp (T.Box (T.Box δ)) (T.Box ψ))) :=
      SY T _ _ _ n2 (h2 _ _)
    have n6 : T.Thm (T.imp (T.Box δ) (T.Box ψ)) := SR T _ _ _ n4 (h3 δ)
    have n7 : T.Thm (T.imp (T.Box δ) ψ) := SY T _ _ _ n6 h
    exact T.mp _ _ n7 (h1 _ (T.mp _ _ d2 n7))
  have hg2 : ∀ T : ProvTheory, Consistent T → HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
      ¬ T.Thm (tNeg T (T.Box T.bot)) :=
    fun T hc h1 h2 h3 hd h => hc (hlob T h1 h2 h3 hd T.bot h)
  have hdiag : ∀ T : ProvTheory, Consistent T → T.Thm (tNeg T (T.Box T.bot)) →
      ¬ HBL1 T ∨ ¬ HBL2 T ∨ ¬ HBL3 T ∨ ¬ HasNegBoxDiag T := by
    intro T hc h
    by_cases a : HBL1 T
    · by_cases b : HBL2 T
      · by_cases c : HBL3 T
        · exact Or.inr (Or.inr (Or.inr (fun d => hg2 T hc a b c d h)))
        · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inl b)
    · exact Or.inl a
  -- (4) guarded provability
  have h4 : ∀ T : ProvTheory, Consistent T → HBL1 T → HBL2 T → HBL3 T → HasNegBoxDiag T →
      T.Thm (tNeg (guardedTheory T) ((guardedTheory T).Box (guardedTheory T).bot)) ∧
      HBL2 (guardedTheory T) ∧ ¬ HBL1 (guardedTheory T) := by
    intro T hc h1 h2 h3 hd
    refine ⟨?_, ?_, ?_⟩
    · show T.Thm (T.imp (tAnd T (T.Box T.bot) (tNeg T (T.Box T.bot))) T.bot)
      exact MPC T [tAnd T (T.Box T.bot) (tNeg T (T.Box T.bot))]
        (T.imp (T.Box T.bot) (T.imp (T.imp (T.Box T.bot) T.bot) T.bot)) T.bot
        (AS T [] [] (tAnd T (T.Box T.bot) (tNeg T (T.Box T.bot)))) (LIFT T _ _ (DNI T _))
    · intro φ ψ
      show T.Thm (T.imp (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
        (T.imp (tAnd T (T.Box φ) (tNeg T (T.Box T.bot)))
          (tAnd T (T.Box ψ) (tNeg T (T.Box T.bot)))))
      have e1 : T.Thm (List.foldr T.imp (T.Box (T.imp φ ψ))
          [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)),
            tAnd T (T.Box φ) (tNeg T (T.Box T.bot))]) :=
        MPC T _ (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot))) _
          (LIFT T _ _ (CE1i T _ _))
          (AS T [] [tAnd T (T.Box φ) (tNeg T (T.Box T.bot))]
            (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot))))
      have e2 : T.Thm (List.foldr T.imp (T.Box φ)
          [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)),
            tAnd T (T.Box φ) (tNeg T (T.Box T.bot))]) :=
        MPC T _ (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))) _
          (LIFT T _ _ (CE1i T _ _))
          (AS T [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot))] []
            (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))))
      have e3 : T.Thm (List.foldr T.imp (tNeg T (T.Box T.bot))
          [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)),
            tAnd T (T.Box φ) (tNeg T (T.Box T.bot))]) :=
        MPC T _ (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))) _
          (LIFT T _ _ (CE2i T _ _))
          (AS T [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot))] []
            (tAnd T (T.Box φ) (tNeg T (T.Box T.bot))))
      have e4 : T.Thm (List.foldr T.imp (T.Box ψ)
          [tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)),
            tAnd T (T.Box φ) (tNeg T (T.Box T.bot))]) :=
        MPC T _ (T.Box φ) _ (MPC T _ (T.Box (T.imp φ ψ)) _ (LIFT T _ _ (h2 φ ψ)) e1) e2
      exact MPC T _ (tNeg T (T.Box T.bot)) _
        (MPC T _ (T.Box ψ) _ (LIFT T _ _ (CIi T _ _)) e4) e3
    · intro hg
      have h5 : T.Thm (tAnd T (T.Box (T.imp T.bot T.bot)) (tNeg T (T.Box T.bot))) :=
        hg _ (IS T T.bot)
      exact hg2 T hc h1 h2 h3 hd (CE2 T _ _ h5)
  -- (3) GL
  let TG : ProvTheory :=
    { Form := ModalForm, bot := ModalForm.bot, imp := ModalForm.imp, Box := ModalForm.box,
      Thm := GLProof, axK := GLProof.axK, axS := GLProof.axS, axDN := GLProof.axDN,
      mp := fun _ _ h1 h2 => GLProof.mp h1 h2 }
  have h3a : ∀ φ : ModalForm, GLProof (.imp (.box φ) (.box (.box φ))) := by
    intro φ
    have a1 : GLProof (.imp (mAnd φ (.box φ)) φ) := CE1i TG φ (ModalForm.box φ)
    have a2 : GLProof (.imp (mAnd φ (.box φ)) (.box φ)) := CE2i TG φ (ModalForm.box φ)
    have a3 : GLProof (.imp (.box (mAnd φ (.box φ))) (.box φ)) :=
      GLProof.mp (GLProof.axDist _ _) (GLProof.nec a1)
    have a4 : GLProof (.imp φ (.imp (.box (mAnd φ (.box φ))) (mAnd φ (.box φ)))) :=
      MPC TG [φ, ModalForm.box (mAnd φ (ModalForm.box φ))] (ModalForm.box φ)
        (mAnd φ (ModalForm.box φ))
        (MPC TG [φ, ModalForm.box (mAnd φ (ModalForm.box φ))] φ _
          (LIFT TG _ _ (CIi TG φ (ModalForm.box φ)))
          (AS TG [] [ModalForm.box (mAnd φ (ModalForm.box φ))] φ))
        (MPC TG [φ, ModalForm.box (mAnd φ (ModalForm.box φ))]
          (ModalForm.box (mAnd φ (ModalForm.box φ))) (ModalForm.box φ) (LIFT TG _ _ a3)
          (AS TG [φ] [] (ModalForm.box (mAnd φ (ModalForm.box φ)))))
    have a5 : GLProof (.imp (.box φ)
        (.box (.imp (.box (mAnd φ (.box φ))) (mAnd φ (.box φ))))) :=
      GLProof.mp (GLProof.axDist _ _) (GLProof.nec a4)
    have a6 : GLProof (.imp (.box φ) (.box (mAnd φ (.box φ)))) :=
      SY TG _ _ _ a5 (GLProof.axLob _)
    have a7 : GLProof (.imp (.box (mAnd φ (.box φ))) (.box (.box φ))) :=
      GLProof.mp (GLProof.axDist _ _) (GLProof.nec a2)
    exact SY TG _ _ _ a6 a7
  have h3b : GLProof (mIff mCon (mNeg (.box mCon))) := by
    have l1 : GLProof (.imp (.box mCon) (.box .bot)) := GLProof.axLob .bot
    have k1 : GLProof (.imp mCon (mNeg (.box mCon))) :=
      MPC TG [mCon, ModalForm.box mCon] (ModalForm.box ModalForm.bot) ModalForm.bot
        (AS TG [] [ModalForm.box mCon] mCon)
        (MPC TG [mCon, ModalForm.box mCon] (ModalForm.box mCon) (ModalForm.box ModalForm.bot)
          (LIFT TG _ _ l1) (AS TG [mCon] [] (ModalForm.box mCon)))
    have l2 : GLProof (.imp (.box .bot) (.box mCon)) :=
      GLProof.mp (GLProof.axDist _ _) (GLProof.nec (GLProof.axK .bot (.box .bot)))
    have k2 : GLProof (.imp (mNeg (.box mCon)) mCon) :=
      MPC TG [mNeg (ModalForm.box mCon), ModalForm.box ModalForm.bot] (ModalForm.box mCon)
        ModalForm.bot
        (AS TG [] [ModalForm.box ModalForm.bot] (mNeg (ModalForm.box mCon)))
        (MPC TG [mNeg (ModalForm.box mCon), ModalForm.box ModalForm.bot]
          (ModalForm.box ModalForm.bot) (ModalForm.box mCon) (LIFT TG _ _ l2)
          (AS TG [mNeg (ModalForm.box mCon)] [] (ModalForm.box ModalForm.bot)))
    exact CI TG _ _ k1 k2
  have h3c : ∀ F : KripkeFrame, IsGLFrame F → ∀ φ : ModalForm, GLProof φ →
      ValidInFrame F φ := by
    intro Fr hfr φ hp
    obtain ⟨htrans, hwf⟩ := hfr
    induction hp with
    | axK _ _ => intro _ _ h1 _; exact h1
    | axS _ _ _ => intro _ _ h1 h2 h3; exact h1 h3 (h2 h3)
    | axDN _ => intro _ _ h; by_contra hn; exact h hn
    | axDist _ _ => intro _ _ h1 h2 u hu; exact h1 u hu (h2 u hu)
    | axLob a =>
      intro V w h u hu
      exact hwf.induction (C := fun u => Fr.Rel w u → Forces Fr V u a) u
        (fun x ih hx => h x hx (fun v hv => ih v hv (htrans _ _ _ hx hv))) hu
    | @mp _ _ _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
    | @nec _ _ ih => intro V _ u _; exact ih V u
  have h3d : ¬ GLProof .bot ∧ ¬ GLProof mCon ∧ ¬ GLProof (.box .bot) := by
    have wf0 : IsGLFrame (⟨Unit, fun _ _ => False⟩ : KripkeFrame) :=
      ⟨fun _ _ _ h _ => h, ⟨fun a => Acc.intro a (fun _ h => False.elim h)⟩⟩
    have wf1 : IsGLFrame (⟨Bool, fun a b => a = false ∧ b = true⟩ : KripkeFrame) := by
      refine ⟨fun _ _ _ h1 h2 => absurd (h1.2.symm.trans h2.1) (by decide), ?_⟩
      have acc_t : Acc (fun x y : Bool => y = false ∧ x = true) true :=
        Acc.intro true (fun _ h => absurd h.1 (by decide))
      have acc_f : Acc (fun x y : Bool => y = false ∧ x = true) false :=
        Acc.intro false (fun y h => by rw [h.2]; exact acc_t)
      exact ⟨fun a => by cases a; exacts [acc_f, acc_t]⟩
    refine ⟨fun hp => h3c _ wf0 _ hp (fun _ _ => True) (),
      fun hp => h3c _ wf0 _ hp (fun _ _ => True) () (fun _ h => h),
      fun hp => h3c _ wf1 _ hp (fun _ _ => True) false true ⟨rfl, rfl⟩⟩
  refine ⟨hlob, hg2, hdiag, h3a, h3b, h3c, h3d, h4, ?_, ?_, ?_, ?_⟩
  · -- drop HBL1
    exact ⟨
      { Form := Bool, bot := false, imp := fun a b => !a || b, Box := fun _ => false,
        Thm := fun a => a = true,
        axK := fun a b => by cases a <;> cases b <;> rfl,
        axS := fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
        axDN := fun a => by cases a <;> rfl,
        mp := fun a _ h1 h2 => by rw [show a = true from h2] at h1; exact h1 },
      fun h => Bool.false_ne_true h, rfl, fun _ _ => rfl,
      fun h => Bool.false_ne_true (h true rfl)⟩
  · -- drop HBL2
    exact ⟨
      { Form := Bool → Bool, bot := fun _ => false, imp := fun f g w => !f w || g w,
        Box := fun f _ => f true || f false, Thm := fun f => ∀ w, f w = true,
        axK := fun f g w => by
          show (!f w || (!g w || f w)) = true
          cases f w <;> cases g w <;> rfl,
        axS := fun f g h w => by
          show (!(!f w || (!g w || h w)) || (!(!f w || g w) || (!f w || h w))) = true
          cases f w <;> cases g w <;> cases h w <;> rfl,
        axDN := fun f w => by
          show (!(!(!f w || false) || false) || f w) = true
          cases f w <;> rfl,
        mp := fun f g h1 h2 w => by
          have h3 : (!f w || g w) = true := h1 w
          rw [h2 w] at h3
          exact h3 },
      fun h => Bool.false_ne_true (h true), fun _ => rfl,
      fun f h _ => by
        show (f true || f false) = true
        simp [h true],
      fun f w => by
        show (!(f true || f false) || ((f true || f false) || (f true || f false))) = true
        cases f true <;> cases f false <;> rfl,
      fun h => Bool.false_ne_true (h (fun w => w) (fun _ => false) true)⟩
  · -- drop HBL3
    exact ⟨
      { Form := Fin 3 → Bool, bot := fun _ => false, imp := fun f g w => !f w || g w,
        Box := fun f w => f w && f (w + 1), Thm := fun f => ∀ w, f w = true,
        axK := fun f g w => by
          show (!f w || (!g w || f w)) = true
          cases f w <;> cases g w <;> rfl,
        axS := fun f g h w => by
          show (!(!f w || (!g w || h w)) || (!(!f w || g w) || (!f w || h w))) = true
          cases f w <;> cases g w <;> cases h w <;> rfl,
        axDN := fun f w => by
          show (!(!(!f w || false) || false) || f w) = true
          cases f w <;> rfl,
        mp := fun f g h1 h2 w => by
          have h3 : (!f w || g w) = true := h1 w
          rw [h2 w] at h3
          exact h3 },
      fun h => Bool.false_ne_true (h 0), fun _ => rfl,
      fun f h w => by
        have h' : ∀ u, f u = true := h
        show (f w && f (w + 1)) = true
        simp [h'],
      fun f g w => by
        show (!((!f w || g w) && (!f (w + 1) || g (w + 1))) ||
          (!(f w && f (w + 1)) || (g w && g (w + 1)))) = true
        cases f w <;> cases g w <;> cases f (w + 1) <;> cases g (w + 1) <;> rfl,
      fun h => Bool.false_ne_true (h (fun w => decide (w ≠ 2)) 0)⟩
  · -- drop the diagonal lemma
    exact ⟨
      { Form := Bool, bot := false, imp := fun a b => !a || b, Box := fun a => a,
        Thm := fun a => a = true,
        axK := fun a b => by cases a <;> cases b <;> rfl,
        axS := fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
        axDN := fun a => by cases a <;> rfl,
        mp := fun a _ h1 h2 => by rw [show a = true from h2] at h1; exact h1 },
      fun h => Bool.false_ne_true h, rfl, fun _ h => h,
      fun a b => by cases a <;> cases b <;> rfl,
      fun a => by cases a <;> rfl,
      fun h => by
        obtain ⟨d, hd⟩ := h false
        cases d <;> exact Bool.false_ne_true hd⟩
