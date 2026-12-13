import OMAStatements.S_mo_304854
import Mathlib

/-!
Almost inclusion is transitive by taking a finite union of exceptions.
Cofinality thus extends any separator, and restriction preserves a pre-gap.
-/

open OMA.S_mo_304854 in
theorem OMA.solution : type_of% @OMA.S_mo_304854.main := by
  have trans {a b c : Set ℕ} (h : AlmostSubset a b) (k : AlmostSubset b c) :
      AlmostSubset a c := by
    unfold AlmostSubset at *
    apply (h.union k).subset
    intro x hx
    by_cases e : x ∈ b
    · exact Or.inr ⟨e, hx.2⟩
    · exact Or.inl ⟨hx.1, e⟩
  constructor
  · intro I' I J' J _ _ _ _ A B f g hf hg h
    obtain ⟨ha,hb,hab⟩ := h
    refine ⟨⟨fun i j e => ha _ _ (f.strictMono e), fun i j e => hb _ _ (g.strictMono e),
      fun i j => hab _ _⟩, ?_⟩
    constructor
    · rintro ⟨C,u,v⟩
      exact ⟨C, fun i => u (f i), fun j => v (g j)⟩
    · rintro ⟨C,u,v⟩
      refine ⟨C, ?_, ?_⟩
      · intro i
        obtain ⟨j,hj⟩ := hf i
        rcases hj.eq_or_lt with rfl | e
        · exact u j
        · exact trans (ha _ _ e).1 (u j)
      · intro i
        obtain ⟨j,hj⟩ := hg i
        rcases hj.eq_or_lt with rfl | e
        · exact v j
        · exact trans (v j) (hb _ _ e).1
  · rintro I₀ I J _ _ _ ⟨f⟩ h
    have no (A : I → Set ℕ) (B : J → Set ℕ) (p : IsPreGap A B) : False :=
      h ⟨A ∘ f, B, fun i j e => p.1 _ _ (f.strictMono e), p.2.1, fun i j => p.2.2 _ _⟩
    exact ⟨fun ⟨A,B,p⟩ => no A B p, fun A B p => (no A B p).elim⟩
