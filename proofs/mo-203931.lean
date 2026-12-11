import OMAStatements.S_mo_203931
import Mathlib

/-!
Commutativity is the defining equation of the fibre product `X x_Y U`. For the pullback property,
the hypothesis `(f x, y u) = (t, t)` gives `f x = t = y u`, so the underlying pair of `w` is itself
an element of `X x_Y U`; uniqueness holds because the first condition fixes the underlying pair.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  refine ⟨fun p => Prod.ext p.2 rfl, ?_⟩
  intro w t h
  have h1 : f w.1.1 = t := (Prod.mk.inj h).1
  have h2 : y w.1.2 = t := (Prod.mk.inj h).2
  refine ⟨⟨w.1, h1.trans h2.symm⟩, ⟨rfl, h2⟩, ?_⟩
  rintro q ⟨hq, -⟩
  exact Subtype.ext hq
