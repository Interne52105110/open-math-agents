import OMAStatements.S_mo_299149
import Mathlib

/-!
Translate derivations by commuting the translations with substitution and shift.
Primitive recursion gives the unique Peano isomorphism. Soundness follows by
tracking the environment under each binder.
-/

open OMA.S_mo_299149 in
theorem OMA.solution : type_of% @OMA.S_mo_299149.main := by
  have down (c : SetCoding) (I : SetForm → Prop) (Z : TwoSortedForm → Prop)
      (h : ∀ p, Z p → IProv1 I (elimSort c p)) :
      ∀ p, IProv2 Z p → IProv1 I (elimSort c p) := by
    have sh (p : TwoSortedForm) (k : Nat) :
        elimSort c (shift2 1 k p) = shift1 1 k (elimSort c p) := by
      have z (n : Nat) : shiftIdx 1 (n+1) 0 = 0 := if_pos (Nat.succ_pos n)
      induction p generalizing k <;>
        simp_all only [shift2, elimSort, shift1, c.shift_dom, c.shift_isZero,
          c.shift_isSucc, c.shift_isAdd, c.shift_isMul]
    have su (p : TwoSortedForm) (k v : Nat) :
        elimSort c (subst2 k v p) = subst1 k v (elimSort c p) := by
      have z (n m : Nat) : substIdx (n+1) m 0 = 0 := if_pos (Nat.succ_pos n)
      induction p generalizing k v <;>
        simp_all only [subst2, elimSort, subst1, c.subst_dom, c.subst_isZero,
          c.subst_isSucc, c.subst_isAdd, c.subst_isMul]
    intro p hp
    induction hp with
    | ax a => exact h _ a
    | k => exact IProv1.k
    | s => exact IProv1.s
    | efq => exact IProv1.efq
    | andIntro => exact IProv1.andIntro
    | andElimL => exact IProv1.andElimL
    | andElimR => exact IProv1.andElimR
    | orIntroL => exact IProv1.orIntroL
    | orIntroR => exact IProv1.orIntroR
    | orElim => exact IProv1.orElim
    | mp _ _ a b => exact IProv1.mp a b
    | allSElim v => rw [elimSort, su]; exact IProv1.allElim v
    | exSIntro v => rw [elimSort, su]; exact IProv1.exIntro v
    | @allNElim p v =>
      have a := IProv1.allElim (S := I) (p := .imp (c.dom 0) (elimSort c p)) v
      rw [subst1, c.subst_dom] at a
      simp only [elimSort, su]
      exact a
    | @exNIntro p v =>
      have a := IProv1.exIntro (S := I) (p := .and (c.dom 0) (elimSort c p)) v
      rw [subst1, c.subst_dom] at a
      simp only [elimSort, su]
      exact a
    | allSIntro _ a => rw [elimSort, sh] at a; exact IProv1.allIntro a
    | exSElim _ a => rw [elimSort, sh] at a; exact IProv1.exElim a
    | allNIntro _ a => rw [elimSort, sh] at a; exact IProv1.allIntro a
    | exNElim _ a => rw [elimSort, sh] at a; exact IProv1.exElim a
  have up (I : SetForm → Prop) (Z : TwoSortedForm → Prop)
      (h : ∀ p, I p → IProv2 Z (embed1 p)) :
      ∀ p, IProv1 I p → IProv2 Z (embed1 p) := by
    have sh (p : SetForm) (k : Nat) : embed1 (shift1 1 k p) = shift2 1 k (embed1 p) := by
      induction p generalizing k <;> simp_all only [shift1, shift2, embed1]
    have su (p : SetForm) (k v : Nat) :
        embed1 (subst1 k v p) = subst2 k v (embed1 p) := by
      induction p generalizing k v <;> simp_all only [subst1, subst2, embed1]
    intro p hp
    induction hp with
    | ax a => exact h _ a
    | k => exact IProv2.k
    | s => exact IProv2.s
    | efq => exact IProv2.efq
    | andIntro => exact IProv2.andIntro
    | andElimL => exact IProv2.andElimL
    | andElimR => exact IProv2.andElimR
    | orIntroL => exact IProv2.orIntroL
    | orIntroR => exact IProv2.orIntroR
    | orElim => exact IProv2.orElim
    | mp _ _ a b => exact IProv2.mp a b
    | allElim v => rw [embed1, su]; exact IProv2.allSElim v
    | exIntro v => rw [embed1, su]; exact IProv2.exSIntro v
    | allIntro _ a => rw [embed1, sh] at a; exact IProv2.allSIntro a
    | exElim _ a => rw [embed1, sh] at a; exact IProv2.exSElim a
  have bridge (c : SetCoding) (I : SetForm → Prop) (Z : TwoSortedForm → Prop)
      (u : ∀ p, I p → IProv2 Z (embed1 p))
      (d : ∀ p, Z p → IProv1 I (elimSort c p))
      (e : ∀ p, IProv2 Z (iff2 (embedA p) (embed1 (arithCode c p)))) (p : ArithForm) :
      IProv1 I (arithCode c p) ↔ IProv2 Z (embedA p) :=
    ⟨fun a => IProv2.mp (IProv2.mp IProv2.andElimR (e p)) (up I Z u _ a),
      down c I Z d _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c I Z h
    refine ⟨down c I Z h, fun p hp => ?_⟩
    have a := down c I Z h _ hp
    have b : elimSort c (embed1 p) = p := by
      clear hp a
      induction p <;> simp_all only [embed1, elimSort]
    rwa [b] at a
  · intro c T I Z u d t e p
    have b := bridge c I Z u d e p
    exact ⟨b, b.trans (t p)⟩
  · intro c₁ c₂ I Z u d₁ d₂ e₁ e₂ p
    exact (bridge c₁ I Z u d₁ e₁ p).trans (bridge c₂ I Z u d₂ e₂ p).symm
  have iso {α β : Type} (P1 : PeanoStructure α) (P2 : PeanoStructure β) :
      ∃ f : α → β, ∃ g : β → α,
        (∀ x, g (f x) = x) ∧
        (∀ y, f (g y) = y) ∧
        f P1.zero = P2.zero ∧
        (∀ x, f (P1.succ x) = P2.succ (f x)) ∧
        (∀ x y, f (P1.add x y) = P2.add (f x) (f y)) ∧
        (∀ x y, f (P1.mul x y) = P2.mul (f x) (f y)) ∧
        (∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) → ∀ x, h x = f x) ∧
        (∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
                evalArith P2.toArithStructure (fun n => f (ρ n)) φ) := by
    let f := P1.primRec P2.zero (fun _ => P2.succ)
    let g := P2.primRec P1.zero (fun _ => P1.succ)
    have fz : f P1.zero = P2.zero := P1.primRec_zero _ _
    have gz : g P2.zero = P1.zero := P2.primRec_zero _ _
    have fs (x) : f (P1.succ x) = P2.succ (f x) := P1.primRec_succ _ _ _
    have gs (x) : g (P2.succ x) = P1.succ (g x) := P2.primRec_succ _ _ _
    have l : ∀ x, g (f x) = x :=
      P1.ind _ (by rw [fz, gz]) (by intro x ih; rw [fs, gs, ih])
    have r : ∀ x, f (g x) = x :=
      P2.ind _ (by rw [gz, fz]) (by intro x ih; rw [gs, fs, ih])
    have fa (x) : ∀ y, f (P1.add x y) = P2.add (f x) (f y) :=
      P1.ind _ (by rw [P1.add_zero, fz, P2.add_zero])
        (by intro y ih; rw [P1.add_succ, fs, ih, fs, P2.add_succ])
    have fm (x) : ∀ y, f (P1.mul x y) = P2.mul (f x) (f y) :=
      P1.ind _ (by rw [P1.mul_zero, fz, P2.mul_zero])
        (by intro y ih; rw [P1.mul_succ, fa, ih, fs, P2.mul_succ])
    refine ⟨f, g, l, r, fz, fs, fa, fm, ?_, ?_⟩
    · intro h hz hs
      exact P1.ind _ (hz.trans fz.symm) (by intro x ih; rw [hs, ih, fs])
    · have inj : Function.Injective f := Function.LeftInverse.injective l
      have sur : Function.Surjective f := fun y => ⟨g y, r y⟩
      have ce (ρ : Nat → α) (a : α) :
          consEnv (f a) (fun n => f (ρ n)) = fun n => f (consEnv a ρ n) := by
        funext n; cases n <;> rfl
      intro p ρ
      induction p generalizing ρ with
      | eq => exact inj.eq_iff.symm
      | isZero => simp only [evalArith, ← fz, inj.eq_iff]
      | isSucc => simp only [evalArith, ← fs, inj.eq_iff]
      | isAdd => simp only [evalArith, ← fa, inj.eq_iff]
      | isMul => simp only [evalArith, ← fm, inj.eq_iff]
      | bot => exact Iff.rfl
      | imp _ _ a b => exact imp_congr (a ρ) (b ρ)
      | and _ _ a b => exact and_congr (a ρ) (b ρ)
      | or _ _ a b => exact or_congr (a ρ) (b ρ)
      | all p ih =>
        rw [evalArith, evalArith, sur.forall]
        exact forall_congr' fun a => by rw [ce, ih]
      | ex p ih =>
        rw [evalArith, evalArith, sur.exists]
        exact exists_congr fun a => by rw [ce, ih]
  refine ⟨@iso, ?_, ?_, ?_⟩
  · clear down up bridge
    have transport {α : Type} (e : ℕ ≃ α) : Nonempty (PeanoStructure α) := by
      refine ⟨{ zero := e 0
                succ := fun x => e (e.symm x + 1)
                add := fun x y => e (e.symm x + e.symm y)
                mul := fun x y => e (e.symm x * e.symm y)
                succ_ne_zero := by simp
                succ_inj := by simp
                add_zero := by simp
                add_succ := by simp [Nat.add_assoc]
                mul_zero := by simp
                mul_succ := by simp [Nat.mul_succ]
                ind := ?_
                primRec := fun {γ} z t x => Nat.rec (motive := fun _ => γ) z (fun n => t (e n)) (e.symm x)
                primRec_zero := by simp
                primRec_succ := by simp }⟩
      intro P z t x
      obtain ⟨n, rfl⟩ := e.surjective x
      induction n with
      | zero => exact z
      | succ n ih => simpa using t (e n) ih
    have vi : Function.Injective vN := by
      have card (n) : hfCard (vN n) = n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [vN]
          cases h : vN n with
          | mk xs => rw [h] at ih; exact congrArg Nat.succ ih
      intro x y h
      rw [← card x, h, card]
    have zi : Function.Injective zermelo := by
      intro x y
      induction x generalizing y with
      | zero => cases y <;> simp [zermelo]
      | succ x ih =>
        cases y with
        | zero => simp [zermelo]
        | succ y => intro h; simp only [zermelo, HFTree.mk.injEq, List.cons.injEq] at h; exact congrArg Nat.succ (ih (y := y) h.1)
    obtain ⟨V⟩ := transport (Equiv.ofInjective vN vi)
    obtain ⟨Z⟩ := transport (Equiv.ofInjective zermelo zi)
    obtain ⟨f, _, _, _, _, _, _, _, _, he⟩ := iso V Z
    exact ⟨V, Z, f, rfl, rfl, fun h => absurd (congrArg hfCard h) (by decide), he⟩
  · refine ⟨fun _ => ⟨false, true, false, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ρ ⟨x, y, z, hx, hy, hz, he⟩
    change x = 0 at hx
    change x.succ = y at hy
    change y.succ = z at hz
    change z = x at he
    omega
  · clear down up iso
    let M := natPeano.toArithStructure
    have substE (p : ArithForm) (k v : Nat) (ρ : Nat → Nat) :
        evalArith M ρ (substA k v p) ↔ evalArith M (fun n => ρ (substIdx k v n)) p := by
      have ce (a : Nat) (k v : Nat) (ρ : Nat → Nat) :
          (fun n => consEnv a ρ (substIdx (k+1) (v+1) n)) =
            consEnv a (fun n => ρ (substIdx k v n)) := by
        funext n
        cases n with
        | zero => rfl
        | succ n =>
          simp only [consEnv, substIdx, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          split_ifs with h e
          · rfl
          · rfl
          · have hn : n - 1 + 1 = n := by omega
            change consEnv a ρ n = ρ (n - 1)
            exact congrArg (consEnv a ρ) hn.symm
      induction p generalizing k v ρ with
      | imp _ _ a b => exact imp_congr (a k v ρ) (b k v ρ)
      | and _ _ a b => exact and_congr (a k v ρ) (b k v ρ)
      | or _ _ a b => exact or_congr (a k v ρ) (b k v ρ)
      | all _ ih => simp only [substA, evalArith, ih, ce]
      | ex _ ih => simp only [substA, evalArith, ih, ce]
      | _ => exact Iff.rfl
    have shiftE (p : ArithForm) (k : Nat) (ρ : Nat → Nat) :
        evalArith M ρ (shiftA 1 k p) ↔ evalArith M (fun n => ρ (shiftIdx 1 k n)) p := by
      have ce (a : Nat) (k : Nat) (ρ : Nat → Nat) :
          (fun n => consEnv a ρ (shiftIdx 1 (k+1) n)) =
            consEnv a (fun n => ρ (shiftIdx 1 k n)) := by
        funext n
        cases n with
        | zero => rfl
        | succ n =>
          simp only [consEnv, shiftIdx, Nat.succ_lt_succ_iff]
          split_ifs <;> rfl
      induction p generalizing k ρ with
      | imp _ _ a b => exact imp_congr (a k ρ) (b k ρ)
      | and _ _ a b => exact and_congr (a k ρ) (b k ρ)
      | or _ _ a b => exact or_congr (a k ρ) (b k ρ)
      | all _ ih => simp only [shiftA, evalArith, ih, ce]
      | ex _ ih => simp only [shiftA, evalArith, ih, ce]
      | _ => exact Iff.rfl
    have sub (p v ρ) : evalArith M ρ (substA 0 v p) ↔ evalArith M (consEnv (ρ v) ρ) p := by
      rw [substE]
      have h : (fun n => ρ (substIdx 0 v n)) = consEnv (ρ v) ρ := by
        funext n; cases n <;> simp [substIdx, consEnv]
      rw [h]
    have sh (p a ρ) : evalArith M (consEnv a ρ) (shiftA 1 0 p) ↔ evalArith M ρ p :=
      shiftE p 0 (consEnv a ρ)
    have sound : ∀ p, IProv HAStarAxioms p → ∀ ρ, evalArith M ρ p := by
      intro p hp
      induction hp with
      | ax h => exact h
      | k => exact fun _ a _ => a
      | s => exact fun _ a b c => a c (b c)
      | efq => exact fun _ a => False.elim a
      | andIntro => exact fun _ a b => ⟨a,b⟩
      | andElimL => exact fun _ a => a.1
      | andElimR => exact fun _ a => a.2
      | orIntroL => exact fun _ a => Or.inl a
      | orIntroR => exact fun _ a => Or.inr a
      | orElim => exact fun _ a b c => Or.elim c a b
      | allElim v => exact fun ρ h => (sub _ v ρ).mpr (h (ρ v))
      | exIntro v => exact fun ρ h => ⟨ρ v, (sub _ v ρ).mp h⟩
      | allIntro _ ih => exact fun ρ h a => ih (consEnv a ρ) ((sh _ a ρ).mpr h)
      | exElim _ ih =>
        rintro ρ ⟨a, ha⟩
        exact (sh _ a ρ).mp (ih (consEnv a ρ) ha)
      | mp _ _ a b => exact fun ρ => a ρ (b ρ)
    have con : ¬ IProv HAStarAxioms .bot := fun h => sound _ h (fun _ => 0)
    refine ⟨?_, ?_, sound, con, ?_⟩
    · exact fun P h n => Nat.strongRecOn n h
    · intro P h x
      obtain ⟨m,n⟩ := x
      induction m using Nat.strong_induction_on generalizing n with
      | h m ih =>
        induction n using Nat.strong_induction_on with
        | h n j =>
          apply h
          rintro ⟨a,b⟩ (ha | ⟨ha,hb⟩)
          · exact ih a ha b
          · change a = m at ha
            subst a
            exact j b hb
    · intro c I Z u d t e h
      exact con ((t _).mp ((bridge c I Z u d e _).mp h))
