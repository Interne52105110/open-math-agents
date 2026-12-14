import OMAStatements.S_mo_112224
import Mathlib

/-!
Use coset representatives to identify the function space with the coinduction of a trivial module from the identity subgroup. Shapiro then reduces every degree to the trivial group.
-/

open CategoryTheory OMA.S_mo_112224 in
theorem OMA.solution : type_of% @OMA.S_mo_112224.main := by
  intro H _ G
  let S : Subgroup G := ⊥
  let A := Rep.trivial ℤ S ((H ⧸ G) → ℤ)
  let B := Rep.coind S.subtype A
  let m : G × (H ⧸ G) → H := fun t => t.2.out * t.1.val
  have hm (t : G × (H ⧸ G)) : (m t : H ⧸ G) = t.2 :=
    (QuotientGroup.mk_mul_of_mem _ t.1.property).trans (Quotient.out_eq _)
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨g,u⟩ ⟨h,v⟩ he
      have huv : u = v := (hm (g,u)).symm.trans
        ((congrArg (fun x : H => (x : H ⧸ G)) he).trans (hm (h,v)))
      subst v
      exact Prod.ext (Subtype.ext (mul_left_cancel he)) rfl
    intro x
    let u : H ⧸ G := x
    have hu : u.out⁻¹ * x ∈ G := QuotientGroup.eq.mp (Quotient.out_eq u)
    exact ⟨(⟨_,hu⟩,u), mul_inv_cancel_left _ _⟩
  let E := Equiv.ofBijective m bij
  let _ : Subsingleton S := inferInstanceAs (Subsingleton (⊥ : Subgroup G))
  let L : (H → ℤ) ≃ₗ[ℤ] B.V :=
    { toFun := fun f => ⟨fun g u => f (m (g,u)), by
        intro s g
        rw [Subsingleton.elim s 1, map_one, one_mul, map_one, Module.End.one_apply]⟩
      invFun := fun f x => f.val (E.symm x).1 (E.symm x).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        intro f
        funext x
        exact congrArg f (E.apply_symm_apply x)
      right_inv := by
        intro f
        apply Subtype.ext
        funext g u
        change f.val (E.symm (E (g,u))).1 (E.symm (E (g,u))).2 = f.val g u
        rw [E.symm_apply_apply] }
  have compat (g : G) : L.toLinearMap.comp ((prodIntRep G).ρ g) =
      (B.ρ g).comp L.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext h u
    change f (u.out * h.val * g.val) = f (u.out * (h.val * g.val))
    rw [mul_assoc]
  let i (n : ℕ) : groupCohomology (prodIntRep G) n ≅ groupCohomology A n :=
    groupCohomology.mapIso (B := prodIntRep G) (A := B) (MulEquiv.refl G) L compat n ≪≫
      groupCohomology.coindIso A n
  constructor
  · exact ⟨(i 0 ≪≫ groupCohomology.H0IsoOfIsTrivial A).toLinearEquiv⟩
  intro n
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((isZero_groupCohomology_succ_of_subsingleton A n).of_iso (i (n+1)))
