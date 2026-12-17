import OMAStatements.S_mo_224756
import Mathlib

/-!
The selected canonical instance with the prescribed trace agrees on the small
model. Transfer the universally quantified implication by elementarity.
-/

open FirstOrder FirstOrder.Language in
open OMA.S_mo_224756 in
theorem OMA.solution : type_of% @OMA.S_mo_224756.main := by
  intro S i _ T n φ _ hm K L _ _ _ _ _ _ _ _ _ _ _ _ e sel _ hc hcan t ht c
  obtain ⟨g, hg⟩ := hm K L e
  have he : (g : K → L) = (e : K → L) := funext hg
  obtain ⟨W, hw, htrace⟩ := hc.1 _ ⟨c, rfl⟩
  obtain ⟨d, rfl⟩ := hcan W hw
  have hd := ht _ hw
  rw [← he] at htrace hd ⊢
  let ψ := ((φ.subst (fun j => Term.var (Sum.inl j : Fin n ⊕ Fin n))).imp
    (φ.subst (fun j => Term.var (Sum.inr j : Fin n ⊕ Fin n)))).alls
  have small : ψ.Realize (Sum.elim d c) := by
    apply BoundedFormula.realize_alls.mpr
    intro xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_subst, BoundedFormula.realize_subst]
    change φ.Realize d xs → φ.Realize c xs
    have hx : xs = fun _ => xs 0 := funext fun j => congrArg xs (Subsingleton.elim j 0)
    rw [hx]
    intro h
    change xs 0 ∈ neighborhood φ c
    change g ⁻¹' neighborhood φ (g ∘ d) = neighborhood φ c at htrace
    rw [← htrace]
    exact (g.map_boundedFormula φ d (fun _ => xs 0)).mpr h
  have big := (g.map_formula ψ (Sum.elim d c)).mpr small
  have h := BoundedFormula.realize_alls.mp big (fun _ => t)
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_subst, BoundedFormula.realize_subst] at h
  exact h hd

