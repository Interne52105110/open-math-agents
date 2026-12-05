import OMAStatements.S_mo_224388
import Mathlib

/-!
Every element of `A` is the value of a term over `X`, since such values form a closed set
containing `X`. A homomorphism extending `μ` sends the value of a term to its target
evaluation, which gives necessity and uniqueness; conversely, choosing a term for each
element and evaluating it in the target is well defined and a homomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224388.main := by
  intro I P F S G inc T A B a b X μ _ _ hgen
  have key1 : ∀ g : A → B, (∀ x : X, g x.val = μ x) →
      OMA.S_mo_224388.IsHom a (fun i f => b i (T i f)) g →
      ∀ s : OMA.S_mo_224388.Term P S X,
        g (s.eval a Subtype.val) = s.eval (fun i f => b i (T i f)) μ := by
    intro g hg hh s
    induction s with
    | var x => exact hg x
    | app i f args ih =>
      show g (a i f (fun j => (args j).eval a Subtype.val)) =
        b i (T i f) (fun j => (args j).eval (fun i f => b i (T i f)) μ)
      exact (hh i f (fun j => (args j).eval a Subtype.val)).trans
        (congrArg (b i (T i f)) (funext ih))
  have surj : ∀ y : A, ∃ s : OMA.S_mo_224388.Term P S X, s.eval a Subtype.val = y := by
    have hC := hgen {y | ∃ s : OMA.S_mo_224388.Term P S X, s.eval a Subtype.val = y}
      (fun x hx => show ∃ s : OMA.S_mo_224388.Term P S X, s.eval a Subtype.val = x from
        ⟨.var ⟨x, hx⟩, rfl⟩)
      (by
        intro i f x hx
        have hx' : ∀ j, ∃ s : OMA.S_mo_224388.Term P S X, s.eval a Subtype.val = x j := hx
        choose s hs using hx'
        exact ⟨.app i f s, congrArg (a i f) (funext hs)⟩)
    intro y
    have hy : y ∈ (Set.univ : Set A) := Set.mem_univ y
    rw [← hC] at hy
    exact hy
  constructor
  · rintro ⟨g, ⟨hg, hh⟩, -⟩ s t hst
    exact (key1 g hg hh s).symm.trans ((congrArg g hst).trans (key1 g hg hh t))
  · intro hrel
    choose σ hσ using surj
    refine ⟨fun y => (σ y).eval (fun i f => b i (T i f)) μ, ⟨?_, ?_⟩, ?_⟩
    · intro x
      exact hrel (σ x.val) (.var x) (hσ x.val)
    · intro i f x
      exact hrel (σ (a i f x)) (.app i f (fun j => σ (x j)))
        ((hσ _).trans (congrArg (a i f) (funext fun j => (hσ (x j)).symm)))
    · rintro g' ⟨hg', hh'⟩
      funext y
      exact (congrArg g' (hσ y)).symm.trans (key1 g' hg' hh' (σ y))
