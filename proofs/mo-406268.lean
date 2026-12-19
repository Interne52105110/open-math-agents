import OMAStatements.S_mo_406268
import Mathlib

/-!
The compatible homeomorphism `a` descends along the quotient map `q` to a homeomorphism `g`
of `M` with `g ∘ q = q ∘ a` (continuity of `g` and of its inverse by the universal property
of quotient maps). It has order dividing `n`. If `g` were null, the geometrization and
Mostow hypotheses would make it conjugate to the identity, hence the identity, but `g` moves
the test point of flag `i` to that of flag `j`. A realizing pair symmetry then cannot be
trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  intro T M F K _ _ q hq a hcomp n hn ha flag hfl i j hij haf pl iso null realizes trivial
    hpl hfin hnull hmost hreal htriv
  have hs : Function.Surjective q := hq.surjective
  let gf : M → M := fun y => q (a (Function.surjInv hs y))
  let gi : M → M := fun y => q (a.symm (Function.surjInv hs y))
  have hgf : ∀ x, gf (q x) = q (a x) := fun x =>
    (hcomp _ _).mp (Function.surjInv_eq hs (q x))
  have hgi : ∀ x, gi (q x) = q (a.symm x) := by
    intro x
    apply (hcomp _ _).mpr
    rw [a.apply_symm_apply, a.apply_symm_apply]
    exact Function.surjInv_eq hs (q x)
  let g : M ≃ₜ M :=
    { toFun := gf
      invFun := gi
      left_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hs y
        rw [hgf, hgi, a.symm_apply_apply]
      right_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hs y
        rw [hgi, hgf, a.apply_symm_apply]
      continuous_toFun := by
        rw [hq.continuous_iff]
        have e : gf ∘ q = q ∘ a := funext hgf
        rw [e]
        exact hq.continuous.comp a.continuous
      continuous_invFun := by
        rw [hq.continuous_iff]
        have e : gi ∘ q = q ∘ a.symm := funext hgi
        rw [e]
        exact hq.continuous.comp a.symm.continuous }
  have hgq : ∀ x, g (q x) = q (a x) := hgf
  have hit : ∀ m : Nat, ∀ x, (⇑g)^[m] (q x) = q ((⇑a)^[m] x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, hgq, ih, ← Function.iterate_succ_apply]
  have hgn : ∀ y, (⇑g)^[n] y = y := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [hit, ha]
  have hnotnull : ¬ null g := by
    intro hn0
    obtain ⟨b, h, hiso, hbh⟩ := hfin g (hpl g hgq) ⟨n, hn, hgn⟩
    have hid := hmost h hiso (hnull g b h hn0 hbh)
    have e : g (q (flag i)) = q (flag i) := b.injective (by rw [hbh, hid])
    rw [hgq, haf] at e
    exact hij (hfl e).symm
  obtain ⟨k, hk⟩ := hreal g
  exact ⟨g, k, hgq, hgn, hnotnull, hk, fun ht => hnotnull (htriv k g hk ht)⟩
