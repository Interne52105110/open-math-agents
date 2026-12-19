import OMAStatements.S_mo_354488
import Mathlib

/-!
Pullback induces a bijection on quotients since both composites scale by two.
Rank additivity gives the missing dimension and equivariance transports the witness.
-/

open OMA.S_mo_354488 in
theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hv hw hd
    h1 h2 h3 h4 h5 h6 h7 h8
  let f := (LinearMap.fst K V U).comp pull
  let g := E.liftQ (D.mkQ.comp f) (by
    intro w h
    exact (Submodule.Quotient.mk_eq_zero D).mpr (h3 w h))
  have two : (2 : K) ≠ 0 := by norm_num
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨w,rfl⟩ := E.mkQ_surjective x
    have d : (pull w).1 ∈ D := (Submodule.Quotient.mk_eq_zero D).mp hx
    have e := h4 (pull w) d
    rw [h1] at e
    apply (Submodule.Quotient.mk_eq_zero E).mpr
    simpa [smul_smul, two] using E.smul_mem (2:K)⁻¹ e
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨v,rfl⟩ := D.mkQ_surjective x
    refine ⟨E.mkQ (push ((2:K)⁻¹ • v,0)), ?_⟩
    change D.mkQ (pull (push _)).1 = _
    rw [h2]
    simp [smul_smul, two]
  let i := LinearEquiv.ofBijective g ⟨inj,sur⟩
  have hi (w : W) : i (E.mkQ w) = D.mkQ (pull w).1 := rfl
  have eqv (u : G) (x : W ⧸ E) : i (s u x) = t u (i x) := by
    obtain ⟨w,rfl⟩ := E.mkQ_surjective x
    rw [h7, hi, hi, h6, h5]
  have de := i.finrank_eq
  have dv := D.finrank_quotient_add_finrank
  have dw := E.finrank_quotient_add_finrank
  have he : Module.finrank K E = 20 := by omega
  refine ⟨he,by omega,⟨i,hi,eqv⟩,?_⟩
  obtain ⟨n,F,ρ,hn,hF,hr,e,h⟩ := h8 he
  refine ⟨n,F,ρ,hn,hF,hr,e.trans i,fun u x => ?_⟩
  change i (e (ρ u x)) = t u (i (e x))
  rw [h,eqv]
