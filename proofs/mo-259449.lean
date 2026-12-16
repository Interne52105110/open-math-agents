import OMAStatements.S_mo_259449
import Mathlib

/-!
Translation respects evaluation by induction, and the axioms are Boolean tautologies.
For a closed translation construct a bounded proof of the formula or its negation
depending on its truth value. Each extra conjunction of identities costs eight nodes.
-/

open OMA.S_mo_259449 in
theorem OMA.solution : type_of% @OMA.S_mo_259449.main := by
  have tr (k : ℕ) (R : (Fin k → ℕ) → Bool) (ρ : ℕ → ℕ) (φ : BForm k) :
      evalProp R (pwTrans ρ φ) = evalBForm R ρ φ := by
    induction φ generalizing ρ with
    | eq a b => simp only [pwTrans, evalBForm]; split <;> simp_all [evalProp]
    | lt a b => simp only [pwTrans, evalBForm]; split <;> simp_all [evalProp]
    | rel => rfl
    | and _ _ i j | or _ _ i j | imp _ _ i j => simp [pwTrans, evalProp, evalBForm, i, j]
    | ball x b a ih =>
      rw [pwTrans, evalBForm]
      induction evalTerm ρ b with
      | zero => rfl
      | succ n h => rw [bigAnd, evalProp, boolAll, h, ih]
    | bex x b a ih =>
      rw [pwTrans, evalBForm]
      induction evalTerm ρ b with
      | zero => rfl
      | succ n h => rw [bigOr, evalProp, boolAny, h, ih]
  have sound (k : ℕ) (φ : PropForm k) (h : ∃ B, ProvableIn B φ) (R : (Fin k → ℕ) → Bool) :
      evalProp R φ = true := by
    obtain ⟨_,p,hp⟩ := h
    clear hp
    induction p <;> simp [evalProp] at * <;> grind
  have soundB (k : ℕ) (ρ : ℕ → ℕ) (φ : BForm k) (h : ∃ B, ProvableIn B (pwTrans ρ φ))
      (R : (Fin k → ℕ) → Bool) : evalBForm R ρ φ = true :=
    (tr k R ρ φ) ▸ sound k _ h R
  have ident {k : ℕ} (a : PropForm k) : ProvableIn 5 (.imp a a) :=
    ⟨.mp (.mp (.axS a (.imp a a) a) (.axK a (.imp a a))) (.axK a a), le_rfl⟩
  refine ⟨tr, sound, soundB, ?_, ?_⟩
  · intro k R ρ φ hf
    let D (a : PropForm k) : Prop :=
      ProvableIn (16 * propSize a + 1) (if evalProp R a then a else .imp a .bot)
    have comp {a b c : PropForm k} {m n : ℕ}
        (p : ProvableIn m (.imp a b)) (q : ProvableIn n (.imp b c)) :
        ProvableIn (m + n + 5) (.imp a c) := by
      obtain ⟨u,hu⟩ := p
      obtain ⟨v,hv⟩ := q
      exact ⟨.mp (.mp (.axS a b c) (.mp (.axK _ a) v)) u, by simp only [proofSize]; omega⟩
    have dt : D .top := ⟨.axTop, by change 1 ≤ 16 * 1 + 1; decide⟩
    have df : D .bot := by
      obtain ⟨p,h⟩ := ident (PropForm.bot (k := k))
      exact ⟨p,h.trans (by change 5 ≤ 16 * 1 + 1; decide)⟩
    have da (a b : PropForm k) (ha : D a) (hb : D b) : D (.and a b) := by
      unfold D at *
      rw [evalProp, propSize]
      cases ea : evalProp R a <;> cases eb : evalProp R b <;>
        simp [ea, eb] at ha hb ⊢
      · obtain ⟨p,h⟩ := comp (a := .and a b) ⟨.axAndEL a b, le_refl 1⟩ ha
        exact ⟨p, by omega⟩
      · obtain ⟨p,h⟩ := comp (a := .and a b) ⟨.axAndEL a b, le_refl 1⟩ ha
        exact ⟨p, by omega⟩
      · obtain ⟨p,h⟩ := comp (a := .and a b) ⟨.axAndER a b, le_refl 1⟩ hb
        exact ⟨p, by omega⟩
      · obtain ⟨p,h⟩ := ha
        obtain ⟨q,g⟩ := hb
        exact ⟨.mp (.mp (.axAndI a b) p) q, by simp only [proofSize]; omega⟩
    have dor (a b : PropForm k) (ha : D a) (hb : D b) : D (.or a b) := by
      unfold D at *
      rw [evalProp, propSize]
      cases ea : evalProp R a <;> cases eb : evalProp R b <;>
        simp [ea, eb] at ha hb ⊢
      · obtain ⟨p,h⟩ := ha
        obtain ⟨q,g⟩ := hb
        exact ⟨.mp (.mp (.axOrE a b .bot) p) q, by simp only [proofSize]; omega⟩
      · obtain ⟨q,g⟩ := hb
        exact ⟨.mp (.axOrIR a b) q, by simp only [proofSize]; omega⟩
      all_goals
        obtain ⟨p,h⟩ := ha
        exact ⟨.mp (.axOrIL a b) p, by simp only [proofSize]; omega⟩
    have di (a b : PropForm k) (ha : D a) (hb : D b) : D (.imp a b) := by
      unfold D at *
      rw [evalProp, propSize]
      cases ea : evalProp R a <;> cases eb : evalProp R b <;>
        simp [ea, eb] at ha hb ⊢
      · obtain ⟨p,h⟩ := comp ha (c := b) ⟨.axBot b, le_refl 1⟩
        exact ⟨p, by omega⟩
      · obtain ⟨q,g⟩ := hb
        exact ⟨.mp (.axK b a) q, by simp only [proofSize]; omega⟩
      · obtain ⟨p,h⟩ := ha
        obtain ⟨q,g⟩ := ident (.imp a b)
        have u : ProvableIn (16 * propSize a + 11) (.imp (.imp a b) b) :=
          ⟨.mp (.mp (.axS (.imp a b) a b) q) (.mp (.axK a _) p), by simp only [proofSize]; omega⟩
        obtain ⟨v,hv⟩ := comp u hb
        exact ⟨v, by omega⟩
      · obtain ⟨q,g⟩ := hb
        exact ⟨.mp (.axK b a) q, by simp only [proofSize]; omega⟩
    have aux (φ : BForm k) (ρ : ℕ → ℕ) (hf : IsRFree φ) : D (pwTrans ρ φ) := by
      induction φ generalizing ρ with
      | eq a b | lt a b => rw [pwTrans]; split; exact dt; exact df
      | rel => exact False.elim hf
      | and _ _ i j => exact da _ _ (i ρ hf.1) (j ρ hf.2)
      | or _ _ i j => exact dor _ _ (i ρ hf.1) (j ρ hf.2)
      | imp _ _ i j => exact di _ _ (i ρ hf.1) (j ρ hf.2)
      | ball x b a ih =>
        rw [pwTrans]
        induction evalTerm ρ b with
        | zero => exact dt
        | succ n h => exact da _ _ h (ih _ hf)
      | bex x b a ih =>
        rw [pwTrans]
        induction evalTerm ρ b with
        | zero => exact df
        | succ n h => exact dor _ _ h (ih _ hf)
    refine ⟨fun e => ?_, fun h => soundB k ρ φ ⟨_,h⟩ R⟩
    specialize aux φ ρ hf
    unfold D at aux
    rwa [tr, if_pos e] at aux
  · intro ρ
    constructor
    · rw [pwTrans, evalTerm]
      induction ρ 1 with
      | zero => exact ⟨.axTop, le_rfl⟩
      | succ n ih =>
        obtain ⟨p,h⟩ := ih
        obtain ⟨q,g⟩ := ident (PropForm.atom (k := 1) (fun _ => evalTerm (updateEnv ρ 0 n) (.var 0)))
        exact ⟨.mp (.mp (.axAndI _ _) p) q, by
          exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (le_refl 1) h) (le_refl 1)) g) (le_refl 1)).trans (by omega)⟩
    · intro he h
      have e := soundB 1 ρ (.ball 0 (.var 1) (.rel (fun _ => .var 0))) h (fun _ => false)
      rw [evalBForm, evalTerm] at e
      cases hρ : ρ 1 with
      | zero => omega
      | succ n => simp [hρ, boolAll, evalBForm] at e
