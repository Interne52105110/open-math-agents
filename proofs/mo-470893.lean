import OMAStatements.S_mo_470893
import Mathlib

/-!
A section of the projection has the form `g ↦ (f g, g)`, and such a map is multiplicative for
the semidirect product law exactly when `f` satisfies the crossed homomorphism identity. The
section is determined by its two components, which gives uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470893.main := by
  intro G A _ _ α f
  constructor
  · intro hf
    have hmul : ∀ a b : G,
        (⟨Multiplicative.ofAdd (f (a * b)), a * b⟩ : Multiplicative A ⋊[α] G) =
          ⟨Multiplicative.ofAdd (f a), a⟩ * ⟨Multiplicative.ofAdd (f b), b⟩ := by
      intro a b
      refine SemidirectProduct.ext ?_ rfl
      change Multiplicative.ofAdd (f (a * b)) =
        Multiplicative.ofAdd (f a) * α a (Multiplicative.ofAdd (f b))
      rw [hf a b]
      rfl
    refine ExistsUnique.intro
      (MonoidHom.mk' (fun g => ⟨Multiplicative.ofAdd (f g), g⟩) hmul) ⟨?_, ?_⟩ ?_
    · exact MonoidHom.ext fun _ => rfl
    · exact fun _ => rfl
    · rintro t ⟨h1, h2⟩
      refine MonoidHom.ext fun g => SemidirectProduct.ext ?_ ?_
      · exact congrArg Multiplicative.ofAdd (h2 g)
      · exact DFunLike.congr_fun h1 g
  · rintro ⟨s, ⟨h1, h2⟩, -⟩ g h
    have hr : (s g).right = g := DFunLike.congr_fun h1 g
    have hl : (s h).left = Multiplicative.ofAdd (f h) :=
      congrArg Multiplicative.ofAdd (h2 h)
    rw [← h2 (g * h), map_mul, SemidirectProduct.mul_left, hr, hl, toAdd_mul, h2 g]
