import OMAStatements.S_mo_347743
import Mathlib

/-!
Use constant rows for strong induction and bounded rows for the
converse. In the ordered sum of the naturals and the integers the
initial natural block witnesses both failures.
-/

open OMA.S_mo_347743 in
theorem OMA.solution : type_of% @OMA.S_mo_347743.main := by
  constructor
  · intro M C hc
    let _ := M.instLinearOrder
    constructor
    · intro h
      constructor
      · intro R hr a step b
        refine h _ (hc.2 R hr a) ?_ M.zero b
        intro x y ih
        exact step y (fun z hz => ih x z (.inr ⟨rfl, hz⟩))
      · intro R hr base step
        apply h R hr
        intro x y ih
        rcases M.zero_or_succ x with rfl | ⟨z, rfl⟩
        · exact base y
        · exact step z (fun b => ih z b (.inl (M.lt_succ z))) y
    · rintro ⟨strong, ord⟩ R hr step
      have row (x : M.carrier) (prev : ∀ z, z < x → ∀ b, R z b) : ∀ b, R x b := by
        apply strong R hr x
        intro b ih
        apply step
        rintro z t (hz | ⟨hz, ht⟩)
        · exact prev z hz t
        · change z = x at hz
          subst z
          exact ih t ht
      have rows : ∀ x b z, z ≤ x → R z b := by
        apply ord _ (hc.1 R hr)
        · intro b z hz
          have e : z = M.zero := le_antisymm hz (M.zero_le z)
          subst z
          exact row _ (fun t ht => (not_lt_of_ge (M.zero_le t) ht).elim) b
        · intro x ih b z hz
          exact row z (fun t ht y => ih y t ((M.lt_succ_iff t x).mp
            (lt_of_lt_of_le ht hz))) b
      exact fun x b => rows x b x le_rfl
  · let s : (ℕ ⊕ₗ ℤ) → (ℕ ⊕ₗ ℤ) := fun x =>
      toLex (Sum.map (· + 1) (· + 1) (ofLex x))
    let M : DiscreteOrder := {
      carrier := ℕ ⊕ₗ ℤ
      instLinearOrder := inferInstance
      zero := toLex (.inl 0)
      succ := s
      zero_le := fun _ => bot_le
      lt_succ := by
        rw [Lex.forall]
        rintro (n | z)
        · exact Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self n)
        · exact Sum.Lex.inr_lt_inr_iff.mpr (show z < z + 1 by omega)
      lt_succ_iff := by
        simp only [Lex.forall]
        rintro (n | z) (m | w)
        · exact Sum.Lex.inl_lt_inl_iff.trans
            (Nat.lt_succ_iff.trans Sum.Lex.inl_le_inl_iff.symm)
        · exact iff_of_true (Sum.Lex.inl_lt_inr n (w+1)) (Sum.Lex.inl_le_inr n w)
        · exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_le_inl
        · exact Sum.Lex.inr_lt_inr_iff.trans
            ((show z < w+1 ↔ z ≤ w by omega).trans Sum.Lex.inr_le_inr_iff.symm)
      zero_or_succ := by
        rw [Lex.forall]
        rintro (n | z)
        · cases n with
          | zero => exact .inl rfl
          | succ n => exact .inr ⟨toLex (.inl n), rfl⟩
        · exact .inr ⟨toLex (.inr (z-1)), by simp [s]⟩ }
    let R : (ℕ ⊕ₗ ℤ) → (ℕ ⊕ₗ ℤ) → Prop := fun a _ => (ofLex a).isLeft
    refine ⟨M, R, ?_, ?_⟩
    · intro h
      have st : ∀ a b : ℕ ⊕ₗ ℤ, (∀ x y, LexLT M (x,y) (a,b) → R x y) → R a b := by
        rw [Lex.forall]
        rintro (n | z) b ih
        · rfl
        · exact ih (toLex (.inr (z-1))) b
            (.inl (Sum.Lex.inr_lt_inr_iff.mpr (show z-1 < z by omega)))
      exact Bool.false_ne_true (h st (toLex (.inr 0)) M.zero)
    · intro h
      have st : ∀ a : ℕ ⊕ₗ ℤ, (∀ b, R a b) → ∀ b, R (s a) b := by
        rw [Lex.forall]
        rintro (n | z) ih b <;> exact ih b
      exact Bool.false_ne_true (h (fun _ => rfl) st (toLex (.inr 0)) M.zero)
