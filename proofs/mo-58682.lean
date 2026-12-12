import OMAStatements.S_mo_58682
import Mathlib

/-!
Evaluation of formulas commutes with complete Heyting homomorphisms (induction on formulas).
The canonical embedding `2 → H` and, for a completely meet-prime bottom, the map `x ↦ x ≠ ⊥`
are complete Heyting homomorphisms; pushing models along them gives the logical system morphisms
and the adjunction (all model-level identities hold by `rfl`). For `H₃`, the pushforward of the
constant-`mid` model and of the constant-`top` model along `x ↦ x ≠ ⊥` coincide, which forces
every sentence true in the first model to be true in the second; this contradicts the satisfaction
condition for `r_*` applied to `¬r`.
-/

open OMA.S_mo_58682 in
theorem OMA.solution : type_of% @OMA.S_mo_58682.main := by
  classical
  have hterm : ∀ (H K : CompleteHeytingAlg) (Sig : Signature) (M : HModel H Sig)
      (g : (r : Sig.Rel) → (Fin (Sig.relArity r) → M.carrier) → K.carrier) (n : ℕ)
      (ρ : Fin n → M.carrier) (t : Term Sig n),
      evalTerm (⟨M.carrier, M.funcInterp, g⟩ : HModel K Sig) ρ t = evalTerm M ρ t := by
    intro H K Sig M g n ρ t
    induction t with
    | var i => rfl
    | func f args ih => simp only [evalTerm, ih]
  have key : ∀ (H K : CompleteHeytingAlg) (f : CHAHom H K) (Sig : Signature) (M : HModel H Sig)
      (n : ℕ) (φ : Formula Sig n) (ρ : Fin n → M.carrier),
      f.toFun (evalFormula M ρ φ) = evalFormula
        (⟨M.carrier, M.funcInterp, fun r a => f.toFun (M.relInterp r a)⟩ : HModel K Sig) ρ φ := by
    intro H K f Sig M n φ
    induction φ with
    | bot => intro ρ; exact f.map_bot
    | top => intro ρ; exact f.map_top
    | rel r args => intro ρ; simp only [evalFormula, hterm]
    | and φ ψ ihφ ihψ => intro ρ; simp only [evalFormula]; rw [f.map_inf, ihφ, ihψ]
    | or φ ψ ihφ ihψ => intro ρ; simp only [evalFormula]; rw [f.map_sup, ihφ, ihψ]
    | imp φ ψ ihφ ihψ => intro ρ; simp only [evalFormula]; rw [f.map_himp, ihφ, ihψ]
    | all φ ih =>
      intro ρ
      simp only [evalFormula]
      rw [f.map_sInf]
      congr 1
      funext y
      apply propext
      constructor
      · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (ih _).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨a, rfl⟩, ih _⟩
    | ex φ ih =>
      intro ρ
      simp only [evalFormula]
      rw [f.map_sSup]
      congr 1
      funext y
      apply propext
      constructor
      · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (ih _).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨a, rfl⟩, ih _⟩
  have hmono : ∀ (H K : CompleteHeytingAlg) (f : CHAHom H K) (a b : H.carrier), H.le a b →
      K.le (f.toFun a) (f.toFun b) := by
    intro H K f a b hab
    have e : a = H.inf a b := H.le_antisymm (H.le_inf (H.le_refl _) hab) (H.inf_le_left _ _)
    rw [e, f.map_inf]
    exact K.inf_le_right _ _
  -- the canonical embedding `2 → H`
  have iota : ∀ H : CompleteHeytingAlg, ∃ g : CHAHom twoCHA H,
      (∀ p : Prop, p → g.toFun p = H.top) ∧ (∀ p : Prop, ¬p → g.toFun p = H.bot) := by
    intro H
    have hT : ∀ p : Prop, p → canonEmbed H p = H.top := fun p hp =>
      H.le_antisymm (H.le_top _)
        (H.le_sSup (S := fun x => x = H.top ∧ p = twoCHA.top) ⟨rfl, eq_true hp⟩)
    have hF : ∀ p : Prop, ¬p → canonEmbed H p = H.bot := fun p hp =>
      H.le_antisymm (H.sSup_le fun _ hx => absurd (of_eq_true (And.right hx)) hp) (H.bot_le _)
    have inf_tt : H.inf H.top H.top = H.top :=
      H.le_antisymm (H.inf_le_left _ _) (H.le_inf (H.le_refl _) (H.le_refl _))
    have inf_xb : ∀ x, H.inf x H.bot = H.bot := fun _ =>
      H.le_antisymm (H.inf_le_right _ _) (H.bot_le _)
    have inf_bx : ∀ y, H.inf H.bot y = H.bot := fun _ =>
      H.le_antisymm (H.inf_le_left _ _) (H.bot_le _)
    have sup_tx : ∀ y, H.sup H.top y = H.top := fun _ =>
      H.le_antisymm (H.le_top _) (H.le_sup_left _ _)
    have sup_xt : ∀ x, H.sup x H.top = H.top := fun _ =>
      H.le_antisymm (H.le_top _) (H.le_sup_right _ _)
    have sup_bb : H.sup H.bot H.bot = H.bot :=
      H.le_antisymm (H.sup_le (H.le_refl _) (H.le_refl _)) (H.bot_le _)
    have himp_b : ∀ y, H.himp H.bot y = H.top := fun _ =>
      H.le_antisymm (H.le_top _)
        ((H.himp_spec _ _ _).mp (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))
    have himp_tt : H.himp H.top H.top = H.top :=
      H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.le_top _))
    have himp_tb : H.himp H.top H.bot = H.bot :=
      H.le_antisymm (H.le_trans (H.le_inf (H.le_refl _) (H.le_top _))
        ((H.himp_spec _ _ _).mpr (H.le_refl _))) (H.bot_le _)
    have i_inf : ∀ p q : Prop, canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q) := by
      intro p q
      by_cases hp : p
      · by_cases hq : q
        · rw [hT (p ∧ q) ⟨hp, hq⟩, hT p hp, hT q hq, inf_tt]
        · rw [hF (p ∧ q) (fun h => hq h.2), hT p hp, hF q hq, inf_xb]
      · rw [hF (p ∧ q) (fun h => hp h.1), hF p hp, inf_bx]
    have i_sup : ∀ p q : Prop, canonEmbed H (p ∨ q) = H.sup (canonEmbed H p) (canonEmbed H q) := by
      intro p q
      by_cases hp : p
      · rw [hT (p ∨ q) (Or.inl hp), hT p hp, sup_tx]
      · by_cases hq : q
        · rw [hT (p ∨ q) (Or.inr hq), hF p hp, hT q hq, sup_xt]
        · rw [hF (p ∨ q) (fun h => h.elim hp hq), hF p hp, hF q hq, sup_bb]
    have i_himp : ∀ p q : Prop,
        canonEmbed H (p → q) = H.himp (canonEmbed H p) (canonEmbed H q) := by
      intro p q
      by_cases hp : p
      · by_cases hq : q
        · rw [hT (p → q) (fun _ => hq), hT p hp, hT q hq, himp_tt]
        · rw [hF (p → q) (fun h => hq (h hp)), hT p hp, hF q hq, himp_tb]
      · rw [hT (p → q) (fun h => absurd h hp), hF p hp, himp_b]
    have i_sInf : ∀ S : Prop → Prop, canonEmbed H (∀ p, S p → p) =
        H.sInf (fun y => ∃ x, S x ∧ canonEmbed H x = y) := by
      intro S
      by_cases h : ∀ p, S p → p
      · rw [hT _ h]
        refine H.le_antisymm (H.le_sInf ?_) (H.le_top _)
        rintro y ⟨x, hx, rfl⟩
        rw [hT x (h x hx)]
        exact H.le_refl _
      · obtain ⟨p, hp, hnp⟩ : ∃ p, S p ∧ ¬p := by
          by_contra hc
          exact h fun p hp => Classical.byContradiction fun hnp => hc ⟨p, hp, hnp⟩
        rw [hF _ h]
        refine H.le_antisymm (H.bot_le _)
          (H.le_trans (H.sInf_le (x := canonEmbed H p) ⟨p, hp, rfl⟩) ?_)
        rw [hF p hnp]
        exact H.le_refl _
    have i_sSup : ∀ S : Prop → Prop, canonEmbed H (∃ p, S p ∧ p) =
        H.sSup (fun y => ∃ x, S x ∧ canonEmbed H x = y) := by
      intro S
      by_cases h : ∃ p, S p ∧ p
      · rw [hT _ h]
        obtain ⟨p, hp, hpp⟩ := h
        exact H.le_antisymm (H.le_sSup (x := H.top) ⟨p, hp, hT p hpp⟩) (H.le_top _)
      · rw [hF _ h]
        refine H.le_antisymm (H.bot_le _) (H.sSup_le ?_)
        rintro y ⟨x, hx, rfl⟩
        rw [hF x (fun hxx => h ⟨x, hx, hxx⟩)]
        exact H.le_refl _
    exact ⟨⟨canonEmbed H, hF False id, hT True trivial, i_inf, i_sup, i_himp, i_sInf, i_sSup⟩,
      hT, hF⟩
  -- the map `x ↦ x ≠ ⊥` for a completely meet-prime bottom
  have fhom : ∀ H : CompleteHeytingAlg, H.Nontrivial → H.BotCompletelyMeetPrime →
      ∃ f : CHAHom H twoCHA, ∀ x, f.toFun x ↔ x ≠ H.bot := by
    intro H hnt hmp
    have inf_xb : ∀ x, H.inf x H.bot = H.bot := fun _ =>
      H.le_antisymm (H.inf_le_right _ _) (H.bot_le _)
    have inf_bx : ∀ y, H.inf H.bot y = H.bot := fun _ =>
      H.le_antisymm (H.inf_le_left _ _) (H.bot_le _)
    have sup_bb : H.sup H.bot H.bot = H.bot :=
      H.le_antisymm (H.sup_le (H.le_refl _) (H.le_refl _)) (H.bot_le _)
    have himp_b : ∀ y, H.himp H.bot y = H.top := fun _ =>
      H.le_antisymm (H.le_top _)
        ((H.himp_spec _ _ _).mp (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))
    have mp_inf : ∀ x y, H.inf x y = H.bot → x = H.bot ∨ y = H.bot := by
      intro x y h
      have := hmp (fun z => z = x ∨ z = y) (H.le_antisymm (H.le_trans
        (H.le_inf (H.sInf_le (x := x) (Or.inl rfl)) (H.sInf_le (x := y) (Or.inr rfl)))
        (by rw [h]; exact H.le_refl _)) (H.bot_le _))
      rcases this with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    have himp_xb : ∀ x, x ≠ H.bot → H.himp x H.bot = H.bot := by
      intro x hx
      have h1 : H.le (H.inf (H.himp x H.bot) x) H.bot := (H.himp_spec _ _ _).mpr (H.le_refl _)
      rcases mp_inf _ _ (H.le_antisymm h1 (H.bot_le _)) with h3 | h3
      · exact h3
      · exact absurd h3 hx
    have f_bot : (H.bot ≠ H.bot) = False := propext ⟨fun h => h rfl, False.elim⟩
    have f_top : (H.top ≠ H.bot) = True := propext ⟨fun _ => trivial, fun _ h => hnt h.symm⟩
    have f_inf : ∀ x y, (H.inf x y ≠ H.bot) = (x ≠ H.bot ∧ y ≠ H.bot) := by
      intro x y
      apply propext
      constructor
      · intro h
        refine ⟨fun hx => h ?_, fun hy => h ?_⟩
        · rw [hx]; exact inf_bx y
        · rw [hy]; exact inf_xb x
      · rintro ⟨hx, hy⟩ h
        rcases mp_inf x y h with h1 | h1
        · exact hx h1
        · exact hy h1
    have f_sup : ∀ x y, (H.sup x y ≠ H.bot) = (x ≠ H.bot ∨ y ≠ H.bot) := by
      intro x y
      apply propext
      constructor
      · intro h
        by_contra hc
        apply h
        have hx : x = H.bot := by
          by_contra hx
          exact hc (Or.inl hx)
        have hy : y = H.bot := by
          by_contra hy
          exact hc (Or.inr hy)
        rw [hx, hy]
        exact sup_bb
      · rintro (hx | hx) h
        · exact hx (H.le_antisymm (H.le_trans (H.le_sup_left x y)
            (by rw [h]; exact H.le_refl _)) (H.bot_le _))
        · exact hx (H.le_antisymm (H.le_trans (H.le_sup_right x y)
            (by rw [h]; exact H.le_refl _)) (H.bot_le _))
    have f_himp : ∀ x y, (H.himp x y ≠ H.bot) = (x ≠ H.bot → y ≠ H.bot) := by
      intro x y
      apply propext
      constructor
      · intro h hx hy
        apply h
        rw [hy]
        exact himp_xb x hx
      · intro h hb
        by_cases hx : x = H.bot
        · rw [hx, himp_b] at hb
          exact hnt hb.symm
        · exact h hx (H.le_antisymm (H.le_trans ((H.himp_spec y x y).mp (H.inf_le_left y x))
            (by rw [hb]; exact H.le_refl _)) (H.bot_le _))
    have f_sInf : ∀ S : H.carrier → Prop, (H.sInf S ≠ H.bot) =
        (∀ p : Prop, (∃ x, S x ∧ (x ≠ H.bot) = p) → p) := by
      intro S
      apply propext
      constructor
      · rintro h p ⟨x, hx, rfl⟩ hxb
        apply h
        rw [hxb] at hx
        exact H.le_antisymm (H.sInf_le hx) (H.bot_le _)
      · intro h hS
        exact h _ ⟨H.bot, hmp S hS, rfl⟩ rfl
    have f_sSup : ∀ S : H.carrier → Prop, (H.sSup S ≠ H.bot) =
        (∃ p : Prop, (∃ x, S x ∧ (x ≠ H.bot) = p) ∧ p) := by
      intro S
      apply propext
      constructor
      · intro h
        by_contra hc
        apply h
        refine H.le_antisymm (H.sSup_le ?_) (H.bot_le _)
        intro x hx
        by_cases hxb : x = H.bot
        · rw [hxb]
          exact H.le_refl _
        · exact (hc ⟨_, ⟨x, hx, rfl⟩, hxb⟩).elim
      · rintro ⟨p, ⟨x, hx, rfl⟩, hxb⟩ hs
        exact hxb (H.le_antisymm (H.le_trans (H.le_sSup hx) (by rw [hs]; exact H.le_refl _))
          (H.bot_le _))
    exact ⟨⟨fun x => x ≠ H.bot, f_bot, f_top, f_inf, f_sup, f_himp, f_sInf, f_sSup⟩,
      fun _ => Iff.rfl⟩
  -- satisfaction along the embedding
  have partL : ∀ (H : CompleteHeytingAlg) (Sig : Signature) (g : CHAHom twoCHA H),
      (∀ p : Prop, g.toFun p = H.top ↔ p) → ∀ (M : HModel twoCHA Sig) (φ : Sentence Sig),
        satisfies M φ ↔ satisfies
          (⟨M.carrier, M.funcInterp, fun r a => g.toFun (M.relInterp r a)⟩ : HModel H Sig) φ := by
    intro H Sig g hg M φ
    unfold satisfies
    constructor
    · intro h
      exact (key twoCHA H g Sig M 0 φ Fin.elim0).symm.trans ((hg _).mpr (of_eq_true h))
    · intro h
      exact eq_true ((hg _).mp ((key twoCHA H g Sig M 0 φ Fin.elim0).trans h))
  have h3nt : threeCHA.Nontrivial := by
    intro h
    cases h
  have h3mp : threeCHA.BotCompletelyMeetPrime := by
    intro S hS
    by_contra hb
    have hle : threeCHA.le Three.mid (threeCHA.sInf S) := threeCHA.le_sInf (fun x hx => by
      cases x
      · exact absurd hx hb
      · exact threeCHA.le_refl _
      · trivial)
    rw [hS] at hle
    exact hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H Sig hnt
    obtain ⟨g, hg1, hg2⟩ := iota H
    have hg : ∀ p : Prop, g.toFun p = H.top ↔ p := fun p =>
      ⟨fun h => Classical.byContradiction fun hp => hnt ((hg2 p hp).symm.trans h), hg1 p⟩
    have hsat := partL H Sig g hg
    exact ⟨⟨⟨fun M => ⟨M.carrier, M.funcInterp, fun r a => g.toFun (M.relInterp r a)⟩,
      fun h => ⟨h.toFun, h.map_func, fun r args => hmono _ _ g _ _ (h.map_rel r args)⟩,
      fun _ => rfl, fun _ _ => rfl⟩, id,
      fun {φ ψ} hφψ M hM =>
        (hsat M ψ).mpr (hφψ _ ((hsat M φ).mp hM)),
      fun M φ => hsat M φ⟩, rfl⟩
  · intro H Sig hnt hmp
    obtain ⟨g, hg1, hg2⟩ := iota H
    have hg : ∀ p : Prop, g.toFun p = H.top ↔ p := fun p =>
      ⟨fun h => Classical.byContradiction fun hp => hnt ((hg2 p hp).symm.trans h), hg1 p⟩
    have hsat := partL H Sig g hg
    obtain ⟨f, hf⟩ := fhom H hnt hmp
    have himp_b : ∀ y, H.himp H.bot y = H.top := fun _ =>
      H.le_antisymm (H.le_top _)
        ((H.himp_spec _ _ _).mp (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))
    have himp_tb : H.himp H.top H.bot = H.bot :=
      H.le_antisymm (H.le_trans (H.le_inf (H.le_refl _) (H.le_top _))
        ((H.himp_spec _ _ _).mpr (H.le_refl _))) (H.bot_le _)
    have himp_xb : ∀ x, x ≠ H.bot → H.himp x H.bot = H.bot := by
      intro x hx
      by_contra hne
      have h1 := (hf _).mpr hne
      rw [f.map_himp] at h1
      exact (hf _).mp (h1 ((hf x).mpr hx)) rfl
    have hsatR : ∀ (M : HModel H Sig) (φ : Sentence Sig), satisfies M φ.dneg ↔ satisfies
        (⟨M.carrier, M.funcInterp, fun r a => f.toFun (M.relInterp r a)⟩ : HModel twoCHA Sig) φ := by
      intro M φ
      unfold satisfies
      have k := key H twoCHA f Sig M 0 φ Fin.elim0
      have e1 : evalFormula M Fin.elim0 φ.dneg =
          H.himp (H.himp (evalFormula M Fin.elim0 φ) H.bot) H.bot := rfl
      rw [e1]
      constructor
      · intro h
        refine k.symm.trans (eq_true ((hf _).mpr fun ha => ?_))
        rw [ha, himp_b, himp_tb] at h
        exact hnt h
      · intro h
        have hfa : f.toFun (evalFormula M Fin.elim0 φ) := by
          rw [k]
          exact of_eq_true h
        rw [himp_xb _ ((hf _).mp hfa), himp_b]
    have heta : ∀ a : H.carrier, H.le a (g.toFun (f.toFun a)) := by
      intro a
      by_cases ha : a = H.bot
      · rw [ha]
        exact H.bot_le _
      · rw [hg1 _ ((hf a).mpr ha)]
        exact H.le_top _
    have heps : ∀ p : Prop, twoCHA.le (f.toFun (g.toFun p)) p := by
      intro p h
      by_contra hp
      rw [hg2 p hp] at h
      exact (hf _).mp h rfl
    have hetaLog : ∀ φ : Sentence Sig, entails H Sig φ (Formula.dneg (id φ)) := by
      intro φ M hM
      unfold satisfies at hM ⊢
      show H.himp (H.himp (evalFormula M Fin.elim0 φ) H.bot) H.bot = H.top
      rw [hM, himp_tb, himp_b]
    have hepsLog : ∀ ψ : Sentence Sig, entails twoCHA Sig (id (Formula.dneg ψ)) ψ := by
      intro ψ M hM
      unfold satisfies at hM ⊢
      exact eq_true (Classical.not_not.mp (of_eq_true hM : ¬¬ evalFormula M Fin.elim0 ψ))
    exact ⟨⟨⟨fun M => ⟨M.carrier, M.funcInterp, fun r a => g.toFun (M.relInterp r a)⟩,
      fun h => ⟨h.toFun, h.map_func, fun r args => hmono _ _ g _ _ (h.map_rel r args)⟩,
      fun _ => rfl, fun _ _ => rfl⟩, id,
      fun {φ ψ} hφψ M hM =>
        (hsat M ψ).mpr (hφψ _ ((hsat M φ).mp hM)),
      fun M φ => hsat M φ⟩,
      ⟨⟨fun M => ⟨M.carrier, M.funcInterp, fun r a => f.toFun (M.relInterp r a)⟩,
      fun h => ⟨h.toFun, h.map_func, fun r args => hmono _ _ f _ _ (h.map_rel r args)⟩,
      fun _ => rfl, fun _ _ => rfl⟩, Formula.dneg,
      fun {φ ψ} hφψ M hM =>
        (hsatR M ψ).mpr (hφψ _ ((hsatR M φ).mp hM)),
      fun M φ => hsatR M φ⟩, rfl, rfl,
      ⟨{ etaMod := fun M => ⟨fun x => x, fun _ _ => rfl, fun _ _ => heta _⟩
         etaMod_nat := fun _ => rfl
         epsMod := fun N => ⟨fun x => x, fun _ _ => rfl, fun _ _ => heps _⟩
         epsMod_nat := fun _ => rfl
         triangle_left_mod := fun _ => rfl
         triangle_right_mod := fun _ => rfl
         etaLog := hetaLog
         epsLog := hepsLog }⟩⟩
  · refine ⟨h3nt, fun hb => ?_, h3mp, fun Sig r hr => ?_⟩
    · exact absurd (hb Three.mid) (by intro h; cases h)
    · intro atom
      constructor
      · intro M _
        exact eq_true (Classical.em (evalFormula M Fin.elim0 atom))
      · intro h
        have h1 := h (⟨Unit, fun _ _ => (), fun _ _ => Three.mid⟩ : HModel threeCHA Sig) rfl
        exact absurd h1 (by intro h2; cases h2)
  · refine ⟨fun f hf => ?_, fun Sig r hr ⟨R, hR⟩ => ?_⟩
    · have hbot : ∀ x : fourCHA.carrier, fourCHA.le x (canonEmbed fourCHA False) →
          fourCHA.le x fourCHA.bot := fun x hx =>
        fourCHA.le_trans hx (fourCHA.sSup_le fun _ hy => (of_eq_true (And.right hy)).elim)
      have hpos : ∀ x : fourCHA.carrier, ¬ fourCHA.le x fourCHA.bot → f.toFun x :=
        fun x hx => Classical.byContradiction fun hc => hx (hbot x ((hf x False).mp hc))
      have h1 := hpos ((true, false) : Bool × Bool)
        (fun h => Bool.false_ne_true (And.left h rfl))
      have h2 := hpos ((false, true) : Bool × Bool)
        (fun h => Bool.false_ne_true (And.right h rfl))
      have hinf := f.map_inf ((true, false) : Bool × Bool) ((false, true) : Bool × Bool)
      have hb : fourCHA.inf ((true, false) : Bool × Bool) ((false, true) : Bool × Bool) =
          fourCHA.bot := rfl
      rw [hb, f.map_bot] at hinf
      have hand : twoCHA.inf (f.toFun ((true, false) : Bool × Bool))
          (f.toFun ((false, true) : Bool × Bool)) := And.intro h1 h2
      rw [← hinf] at hand
      exact hand
    · obtain ⟨g3, hg31, _⟩ := iota threeCHA
      obtain ⟨f3, hf3⟩ := fhom threeCHA h3nt h3mp
      have hsat_eq : ∀ (A : CompleteHeytingAlg) (X Y : HModel A Sig), X = Y →
          ∀ θ, satisfies X θ → satisfies Y θ := by
        rintro A X Y rfl θ h
        exact h
      let Mmid : HModel threeCHA Sig := ⟨Unit, fun _ _ => (), fun _ _ => Three.mid⟩
      let Mtop : HModel threeCHA Sig := ⟨Unit, fun _ _ => (), fun _ _ => Three.top⟩
      let N1 : HModel twoCHA Sig := ⟨Unit, fun _ _ => (), fun _ _ => True⟩
      have hmono3 : ∀ θ : Sentence Sig, satisfies Mmid θ → satisfies Mtop θ := by
        intro θ hθ
        unfold satisfies at hθ
        have k1 := key threeCHA twoCHA f3 Sig Mmid 0 θ Fin.elim0
        have hfa : f3.toFun (evalFormula Mmid Fin.elim0 θ) := by
          rw [hθ]
          exact (hf3 _).mpr (by intro h; cases h)
        have hP : satisfies (⟨Mmid.carrier, Mmid.funcInterp,
            fun r a => f3.toFun (Mmid.relInterp r a)⟩ : HModel twoCHA Sig) θ :=
          eq_true (Eq.mp k1 hfa)
        have e1 : (⟨Mmid.carrier, Mmid.funcInterp,
            fun r a => f3.toFun (Mmid.relInterp r a)⟩ : HModel twoCHA Sig) = N1 := by
          show (⟨Unit, fun _ _ => (), fun _ _ => f3.toFun Three.mid⟩ : HModel twoCHA Sig) =
            ⟨Unit, fun _ _ => (), fun _ _ => True⟩
          rw [eq_true ((hf3 Three.mid).mpr (by intro h; cases h))]
        have hN1 : satisfies N1 θ := hsat_eq twoCHA _ _ e1 θ hP
        have k2 := key twoCHA threeCHA g3 Sig N1 0 θ Fin.elim0
        have hQ : satisfies (⟨N1.carrier, N1.funcInterp,
            fun r a => g3.toFun (N1.relInterp r a)⟩ : HModel threeCHA Sig) θ :=
          k2.symm.trans (hg31 _ (of_eq_true hN1))
        have e2 : (⟨N1.carrier, N1.funcInterp,
            fun r a => g3.toFun (N1.relInterp r a)⟩ : HModel threeCHA Sig) = Mtop := by
          show (⟨Unit, fun _ _ => (), fun _ _ => g3.toFun True⟩ : HModel threeCHA Sig) =
            ⟨Unit, fun _ _ => (), fun _ _ => Three.top⟩
          rw [hg31 True trivial]
          rfl
        exact hsat_eq threeCHA _ _ e2 θ hQ
      let atom : Sentence Sig :=
        Formula.rel r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
      have hs1 := R.sat_compat Mmid atom.neg
      have hs2 := R.sat_compat Mtop atom.neg
      rw [hR] at hs1 hs2
      have h1 : satisfies Mmid (R.logF atom.neg) :=
        hs1.mpr (eq_true (show (Three.mid = Three.top) → False from fun h => by cases h))
      have h3 := hs2.mp (hmono3 _ h1)
      exact (of_eq_true h3 : (Three.top = Three.top) → False) rfl
