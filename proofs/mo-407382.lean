import OMAStatements.S_mo_407382
import Mathlib

/-!
The coset and product are invariant. Equal cosets give the subgroup
element relating representatives, and the product determines the second entry.
-/

open OMA.S_mo_407382 in
theorem OMA.solution : type_of% @OMA.S_mo_407382.main := by
  intro G _ P
  let f : ExtBundle P → (G ⧸ P) × G :=
    Quotient.lift (fun a : G × G => ((a.1 : G ⧸ P), a.1 * a.2)) (by
      rintro a b ⟨p, h, k⟩
      apply Prod.ext
      · change (a.1 : G ⧸ P) = (b.1 : G ⧸ P)
        rw [QuotientGroup.eq, h, inv_mul_cancel_left]
        exact p.property
      · change a.1 * a.2 = b.1 * b.2
        rw [h, k, mul_assoc, mul_inv_cancel_left])
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    have hc : (a.1 : G ⧸ P) = (b.1 : G ⧸ P) := congrArg Prod.fst h
    have hm : a.1 * a.2 = b.1 * b.2 := congrArg Prod.snd h
    apply Quotient.sound
    refine ⟨⟨a.1⁻¹ * b.1, QuotientGroup.eq.mp hc⟩, (mul_inv_cancel_left _ _).symm, ?_⟩
    change b.2 = (a.1⁻¹ * b.1)⁻¹ * a.2
    rw [mul_inv_rev, inv_inv, mul_assoc, hm, inv_mul_cancel_left]
  have sur : Function.Surjective f := by
    rintro ⟨u, v⟩
    refine QuotientGroup.induction_on u fun g => ⟨mkExt P (g, g⁻¹ * v), ?_⟩
    exact Prod.ext rfl (mul_inv_cancel_left g v)
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun _ _ => rfl, ?_⟩
  intro q k
  refine Quotient.inductionOn q fun a => ?_
  exact Prod.ext rfl (mul_assoc a.1 a.2 k).symm
