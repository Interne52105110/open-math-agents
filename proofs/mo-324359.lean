import OMAStatements.S_mo_324359
import Mathlib

/-!
Identify the kernel coordinatewise and the cokernel by the surjective product of quotient maps. Add the dimensions.
-/

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_324359.main := by
  intro V _ _ A B ha hb hc hd
  have ek : Nonempty (ker (A.prodMap B) ≃ₗ[ℂ] ker A × ker B) := by
    rw [ker_prodMap]
    exact ⟨{ toFun := fun x => (⟨x.1.1,x.2.1⟩, ⟨x.1.2,x.2.2⟩)
             invFun := fun x => ⟨(x.1.1,x.2.1), x.1.2, x.2.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }⟩
  let f := (range A).mkQ.prodMap (range B).mkQ
  have hs : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := (range A).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (range B).mkQ_surjective y
    exact ⟨(a,b),rfl⟩
  have he : range (A.prodMap B) = ker f := by
    rw [range_prodMap]
    unfold f
    rw [ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have eq : Nonempty (((V × V) ⧸ range (A.prodMap B)) ≃ₗ[ℂ]
      (V ⧸ range A) × (V ⧸ range B)) := by
    rw [he]
    exact ⟨f.quotKerEquivOfSurjective hs⟩
  refine ⟨ek, eq, ?_⟩
  obtain ⟨e⟩ := ek
  obtain ⟨g⟩ := eq
  unfold OMA.S_mo_324359.fredholmIndex
  rw [e.finrank_eq, g.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  omega
