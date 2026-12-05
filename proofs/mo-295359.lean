import OMAStatements.S_mo_295359
import Mathlib

/-!
A connection d gives the A-linear splitting x ↦ (x, d x) of the jet sequence, and a splitting s
gives the connection x ↦ (s x).2; the Leibniz rule of d is exactly the A-linearity of x ↦ (x, d x)
for the twisted action on jets. The two constructions are mutually inverse.
-/

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_295359.main := by
  intro k A M _ _ _ _ _ _ _
  let F : OMA.S_mo_295359.Conn k A M → OMA.S_mo_295359.Split k A M := fun d =>
    ⟨{ toFun := fun x => ((x, d.1 x) : M × OMA.S_mo_295359.Forms k A M),
       map_add' := fun x y => by
         show ((x + y, d.1 (x + y)) : M × OMA.S_mo_295359.Forms k A M) = (x + y, d.1 x + d.1 y)
         rw [map_add],
       map_smul' := fun a x => by
         show ((a • x, d.1 (a • x)) : M × OMA.S_mo_295359.Forms k A M)
           = (a • x, a • d.1 x + x ⊗ₜ[A] KaehlerDifferential.D k A a)
         rw [d.2 a x] }, fun _ => rfl⟩
  let G : OMA.S_mo_295359.Split k A M → OMA.S_mo_295359.Conn k A M := fun s =>
    ⟨{ toFun := fun x => (s.1 x).2,
       map_add' := fun x y =>
         (congrArg (fun p : M × OMA.S_mo_295359.Forms k A M => p.2) (map_add s.1 x y) :),
       map_smul' := fun c x => by
         show (s.1 (c • x)).2 = c • (s.1 x).2
         rw [← algebraMap_smul A c x, map_smul]
         show algebraMap k A c • (s.1 x).2
           + (s.1 x).1 ⊗ₜ[A] KaehlerDifferential.D k A (algebraMap k A c) = _
         rw [Derivation.map_algebraMap, tmul_zero, add_zero, algebraMap_smul] },
     fun a x => by
       show (s.1 (a • x)).2 = a • (s.1 x).2 + x ⊗ₜ[A] KaehlerDifferential.D k A a
       rw [map_smul]
       show a • (s.1 x).2 + (s.1 x).1 ⊗ₜ[A] KaehlerDifferential.D k A a = _
       rw [s.2 x]⟩
  exact ⟨{ toFun := F, invFun := G,
           left_inv := fun d => Subtype.ext (LinearMap.ext fun _ => rfl),
           right_inv := fun s => Subtype.ext (LinearMap.ext fun x => Prod.ext (s.2 x).symm rfl) },
    fun _ _ => rfl⟩
