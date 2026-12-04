import OMAStatements.S_mo_120270
import Mathlib

/-!
If such a bijection `g` exists, injectivity of `g` gives the equivalence of the two fibre
relations. Conversely define `g a = q (f z)` for a chosen preimage `z` of `a` under `p`, and the
inverse by `b ↦ p (f⁻¹ w)` for a chosen preimage `w` of `b` under `q`; the hypothesis shows that
these are independent of the choices and inverse to each other.
-/

theorem OMA.solution : type_of% @OMA.S_mo_120270.main := by
  intro Z W A B p q f hp hq
  constructor
  · rintro ⟨g, hg⟩ z z'
    constructor
    · intro h
      rw [← hg, ← hg, h]
    · intro h
      apply g.injective
      rw [hg, hg, h]
  · intro h
    have hpi : ∀ a, p (Function.surjInv hp a) = a := Function.surjInv_eq hp
    have hqi : ∀ b, q (Function.surjInv hq b) = b := Function.surjInv_eq hq
    refine ⟨⟨fun a => q (f (Function.surjInv hp a)),
      fun b => p (f.symm (Function.surjInv hq b)), fun a => ?_, fun b => ?_⟩, fun z => ?_⟩
    · have h1 := (h (f.symm (Function.surjInv hq (q (f (Function.surjInv hp a)))))
        (Function.surjInv hp a)).2 (by
          rw [Equiv.apply_symm_apply]
          exact hqi _)
      exact h1.trans (hpi a)
    · have h1 := (h (Function.surjInv hp (p (f.symm (Function.surjInv hq b))))
        (f.symm (Function.surjInv hq b))).1 (hpi _)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (hqi b)
    · exact (h (Function.surjInv hp (p z)) z).1 (hpi (p z))
