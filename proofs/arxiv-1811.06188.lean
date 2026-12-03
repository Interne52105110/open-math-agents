import OMAStatements.S_arxiv_1811_06188
import Mathlib

/-!
The range of inl is the kernel of the projection rightHom onto Multiplicative ℤ.
Crossings map to 1 and the seam maps to ofAdd 1, so every strand winding maps to ofAdd 1
and the translation with a given weight maps to ofAdd of the sum of the weights.
This is 1 exactly when that sum is 0.
-/

open OMA.S_arxiv_1811_06188 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  have hl : ∀ l : List (CylindricalBraid n τ),
      (∀ x ∈ l, SemidirectProduct.rightHom x = 1) → SemidirectProduct.rightHom l.prod = 1 := by
    intro l hx
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, map_mul, hx a List.mem_cons_self,
        ih (fun x hm => hx x (List.mem_cons_of_mem a hm)), one_mul]
  have hw : ∀ i, SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd 1 := by
    intro i
    simp only [strandWinding]
    have h1 := hl ((((List.finRange (n + 2)).reverse.filter
      fun j => 0 < j.val ∧ j.val ≤ i.val)).map fun j => (crossing τ j)⁻¹) (by
        simp only [List.mem_map]
        rintro _ ⟨j, -, rfl⟩
        rw [map_inv, crossing, SemidirectProduct.rightHom_inl, inv_one])
    have h2 := hl ((((List.finRange (n + 2)).reverse.filter
      fun j => i.val < j.val)).map (crossing τ)) (by
        simp only [List.mem_map]
        rintro _ ⟨j, -, rfl⟩
        rw [crossing, SemidirectProduct.rightHom_inl])
    rw [map_mul, map_mul, h1, h2, seam, SemidirectProduct.rightHom_inr, one_mul, mul_one]
  have key : SemidirectProduct.rightHom (translation τ weight) =
      Multiplicative.ofAdd (∑ i, weight i) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, translation, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Multiplicative.toAdd (SemidirectProduct.rightHom (strandWinding τ i ^ weight i)) = weight i
    rw [map_zpow, hw, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  rw [key, ofAdd_eq_one]
